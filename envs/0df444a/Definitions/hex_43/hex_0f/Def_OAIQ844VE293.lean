-- Prove2me | Definitions.hex_43.hex_0f.Def_OAIQ844VE293
-- name    : OAIQ844VE293
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:11:21.473765+00:00
-- url     : https://prove2.me/theorems/430f9160-260f-5236-85cf-f2e0a564d97d
-- title:
--   Definitions bundle OAIQ844VE293 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 138 declarations of OpenAI's Lean: 102 definitions and 36 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1060`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1074`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1078`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1081`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1083`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1099`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1218`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1263`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1295`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1311`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1332`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1360`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1366`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1368`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1378`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1382`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1385`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1394`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1420`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1421`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1431` and 62 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE277`, `OAIQ844VE278`, `OAIQ844VE279` and `OAIQ844VE280` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE301`, `OAIQ844VE303`, `OAIQ844VE304`, `OAIQ844VE305`, `OAIQ844VE306`, `OAIQ844VE307` and `OAIQ844VE309`.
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
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_30.hex_f2.Def_OAIQ844VE278
import Definitions.hex_38.hex_e3.Def_OAIQ844VE279
import Definitions.hex_38.hex_e9.Def_OAIQ844VE280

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

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_691 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_5836_1_627 B K H a p

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec27162_7006_1_1050 :
    Nat :=
  ec27162_7006_1_1046 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1060 :
    Nat :=
  ec27162_7006_1_1048 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1074 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_1050

omit g in
@[reducible] noncomputable def ec27162_7006_1_1078 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_0

omit g in
@[reducible] noncomputable def ec27162_7006_1_1081 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_7006_1_1060

omit g in
@[reducible] noncomputable def ec27162_7006_1_1083 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_0

omit g in
@[reducible] noncomputable def ec27162_7006_1_1099 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_136

omit g in
@[reducible] noncomputable def ec27162_7006_1_1107 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_136

omit g in
@[reducible] noncomputable def ec27162_7006_1_1121 :
    Nat :=
  ec27162_7006_1_12 ec27162_7006_1_1074

omit g in
@[reducible] noncomputable def ec27162_7006_1_1130 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_198

omit g in
@[reducible] noncomputable def ec27162_7006_1_1131 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_198

omit g in
@[reducible] noncomputable def ec27162_7006_1_1154 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_7006_1_1131

omit g in
@[reducible] noncomputable def ec27162_7006_1_1158 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_335

omit g in
@[reducible] noncomputable def ec27162_7006_1_1166 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_7006_1_1130

omit g in
@[reducible] noncomputable def ec27162_7006_1_1167 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_1130

omit g in
@[reducible] noncomputable def ec27162_7006_1_1168 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_335

omit g in
@[reducible] noncomputable def ec27162_7006_1_1187 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_448

omit g in
@[reducible] noncomputable def ec27162_7006_1_1191 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_448

omit g in
@[reducible] noncomputable def ec27162_7006_1_1200 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_542

omit g in
@[reducible] noncomputable def ec27162_7006_1_1218 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_1187

omit g in
@[reducible] noncomputable def ec27162_7006_1_1220 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_542

omit g in
@[reducible] noncomputable def ec27162_7006_1_1237 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_611

omit g in
@[reducible] noncomputable def ec27162_7006_1_1263 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_611

omit g in
@[reducible] noncomputable def ec27162_7006_1_1294 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_655

omit g in
@[reducible] noncomputable def ec27162_7006_1_1295 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_655

omit g in
@[reducible] noncomputable def ec27162_7006_1_1311 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_703

omit g in
@[reducible] noncomputable def ec27162_7006_1_1315 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_703

omit g in
@[reducible] noncomputable def ec27162_7006_1_1327 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_750

omit g in
@[reducible] noncomputable def ec27162_7006_1_1332 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_750

omit g in
@[reducible] noncomputable def ec27162_7006_1_1351 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_763

omit g in
@[reducible] noncomputable def ec27162_7006_1_1360 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_792

omit g in
@[reducible] noncomputable def ec27162_7006_1_1366 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_831

omit g in
@[reducible] noncomputable def ec27162_7006_1_1368 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_831

omit g in
@[reducible] noncomputable def ec27162_7006_1_1378 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_860

omit g in
@[reducible] noncomputable def ec27162_7006_1_1382 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_860

omit g in
@[reducible] noncomputable def ec27162_7006_1_1385 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_881

omit g in
@[reducible] noncomputable def ec27162_7006_1_1394 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_881

omit g in
@[reducible] noncomputable def ec27162_7006_1_1420 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_918

omit g in
@[reducible] noncomputable def ec27162_7006_1_1421 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_918

omit g in
@[reducible] noncomputable def ec27162_7006_1_1431 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_939

omit g in
@[reducible] noncomputable def ec27162_7006_1_1433 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_939

omit g in
@[reducible] noncomputable def ec27162_7006_1_1439 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_7006_1_1433

omit g in
@[reducible] noncomputable def ec27162_7006_1_1440 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_958

omit g in
@[reducible] noncomputable def ec27162_7006_1_1442 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_958

omit g in
@[reducible] noncomputable def ec27162_7006_1_1450 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_995

omit g in
@[reducible] noncomputable def ec27162_7006_1_1454 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_995

omit g in
@[reducible] noncomputable def ec27162_7006_1_1499 :
    Nat :=
  Nat.add ec27162_7006_1_1081 ec27162_7006_1_1167

omit g in
@[reducible] noncomputable def ec27162_7006_1_1500 :
    Nat :=
  Nat.add ec27162_7006_1_1078 ec27162_7006_1_1166

omit g in
@[reducible] noncomputable def ec27162_7006_1_1523 :
    Nat :=
  ec27162_7006_1_74 ec27162_7006_1_1499

omit g in
@[reducible] noncomputable def ec27162_7006_1_1564 :
    Nat :=
  Nat.add ec27162_7006_1_1158 ec27162_7006_1_1220

omit g in
@[reducible] noncomputable def ec27162_7006_1_1566 :
    Nat :=
  Nat.add ec27162_7006_1_1154 ec27162_7006_1_1218

omit g in
@[reducible] noncomputable def ec27162_7006_1_1571 :
    Nat :=
  Nat.add ec27162_7006_1_1263 ec27162_7006_1_1166

omit g in
@[reducible] noncomputable def ec27162_7006_1_1580 :
    Nat :=
  ec27162_7006_1_69 ec27162_7006_1_1566

omit g in
@[reducible] noncomputable def ec27162_7006_1_1583 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1564

omit g in
@[reducible] noncomputable def ec27162_7006_1_1629 :
    Nat :=
  Nat.add ec27162_7006_1_1294 ec27162_7006_1_1315

omit g in
@[reducible] noncomputable def ec27162_7006_1_1630 :
    Nat :=
  Nat.add ec27162_7006_1_1200 ec27162_7006_1_1351

omit g in
@[reducible] noncomputable def ec27162_7006_1_1650 :
    Nat :=
  Nat.add ec27162_7006_1_1421 ec27162_7006_1_1166

omit g in
@[reducible] noncomputable def ec27162_7006_1_1657 :
    Nat :=
  Nat.add ec27162_7006_1_1131 ec27162_7006_1_1431

omit g in
@[reducible] noncomputable def ec27162_7006_1_1665 :
    Nat :=
  Nat.add ec27162_7006_1_1450 ec27162_7006_1_1107

omit g in
@[reducible] noncomputable def ec27162_7006_1_1667 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1657

omit g in
@[reducible] noncomputable def ec27162_7006_1_1670 :
    Nat :=
  Nat.add ec27162_7006_1_1440 ec27162_7006_1_1168

omit g in
@[reducible] noncomputable def ec27162_7006_1_1671 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1665

omit g in
@[reducible] noncomputable def ec27162_7006_1_1673 :
    Nat :=
  Nat.add ec27162_7006_1_1439 ec27162_7006_1_1191

omit g in
@[reducible] noncomputable def ec27162_7006_1_1692 :
    Nat :=
  Nat.add ec27162_7006_1_1368 ec27162_7006_1_1394

omit g in
@[reducible] noncomputable def ec27162_7006_1_1696 :
    Nat :=
  Nat.add ec27162_7006_1_1327 ec27162_7006_1_1454

omit g in
@[reducible] noncomputable def ec27162_7006_1_1700 :
    Nat :=
  Nat.add ec27162_7006_1_1420 ec27162_7006_1_1382

omit g in
@[reducible] noncomputable def ec27162_7006_1_1715 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1700

omit g in
@[reducible] noncomputable def ec27162_7006_1_1720 :
    Nat :=
  Nat.add ec27162_7006_1_1385 ec27162_7006_1_1442

omit g in
@[reducible] noncomputable def ec27162_7006_1_1723 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1720

omit g in
@[reducible] noncomputable def ec27162_7006_1_1727 :
    Nat :=
  Nat.add ec27162_7006_1_1311 ec27162_7006_1_1500

omit g in
@[reducible] noncomputable def ec27162_7006_1_1734 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1727

omit g in
@[reducible] noncomputable def ec27162_7006_1_1765 :
    Nat :=
  Nat.add ec27162_7006_1_1083 ec27162_7006_1_1670

omit g in
@[reducible] noncomputable def ec27162_7006_1_1768 :
    Nat :=
  Nat.add ec27162_7006_1_1366 ec27162_7006_1_1571

omit g in
@[reducible] noncomputable def ec27162_7006_1_1769 :
    Nat :=
  Nat.add ec27162_7006_1_1237 ec27162_7006_1_1629

omit g in
@[reducible] noncomputable def ec27162_7006_1_1771 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1765

omit g in
@[reducible] noncomputable def ec27162_7006_1_1772 :
    Nat :=
  Nat.add ec27162_7006_1_1673 ec27162_7006_1_1099

omit g in
@[reducible] noncomputable def ec27162_7006_1_1773 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1768

omit g in
@[reducible] noncomputable def ec27162_7006_1_1774 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1769

omit g in
@[reducible] noncomputable def ec27162_7006_1_1777 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1772

omit g in
@[reducible] noncomputable def ec27162_7006_1_1779 :
    Nat :=
  Nat.add ec27162_7006_1_1332 ec27162_7006_1_1630

omit g in
@[reducible] noncomputable def ec27162_7006_1_1780 :
    Nat :=
  Nat.add ec27162_7006_1_1295 ec27162_7006_1_1650

omit g in
@[reducible] noncomputable def ec27162_7006_1_1782 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1779

omit g in
@[reducible] noncomputable def ec27162_7006_1_1785 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1780

omit g in
@[reducible] noncomputable def ec27162_7006_1_1793 :
    Nat :=
  Nat.add ec27162_7006_1_1715 ec27162_7006_1_1121

omit g in
@[reducible] noncomputable def ec27162_7006_1_1815 :
    Nat :=
  Nat.add ec27162_7006_1_1360 ec27162_7006_1_1692

omit g in
@[reducible] noncomputable def ec27162_7006_1_1819 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1815

omit g in
@[reducible] noncomputable def ec27162_7006_1_1821 :
    Nat :=
  Nat.add ec27162_7006_1_1378 ec27162_7006_1_1696

omit g in
@[reducible] noncomputable def ec27162_7006_1_1824 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1821

omit g in
@[reducible] noncomputable def ec27162_7006_1_1848 :
    Nat :=
  Nat.add ec27162_7006_1_1583 ec27162_7006_1_1667

omit g in
@[reducible] noncomputable def ec27162_7006_1_1870 :
    Nat :=
  Nat.add ec27162_7006_1_1523 ec27162_7006_1_1723

omit g in
@[reducible] noncomputable def ec27162_7006_1_1893 :
    Nat :=
  Nat.add ec27162_7006_1_1777 ec27162_7006_1_1580

omit g in
@[reducible] noncomputable def ec27162_7006_1_1925 :
    Nat :=
  Nat.add ec27162_7006_1_1773 ec27162_7006_1_1734

omit g in
@[reducible] noncomputable def ec27162_7006_1_1938 :
    Nat :=
  Nat.add ec27162_7006_1_1782 ec27162_7006_1_1819

omit g in
@[reducible] noncomputable def ec27162_7006_1_1940 :
    Nat :=
  Nat.add ec27162_7006_1_1824 ec27162_7006_1_1785

omit g in
@[reducible] noncomputable def ec27162_7006_1_1943 :
    Nat :=
  Nat.add ec27162_7006_1_1671 ec27162_7006_1_1893

omit g in
@[reducible] noncomputable def ec27162_7006_1_1952 :
    Nat :=
  Nat.add ec27162_7006_1_1793 ec27162_7006_1_1870

omit g in
@[reducible] noncomputable def ec27162_7006_1_1969 :
    Nat :=
  Nat.add ec27162_7006_1_1774 ec27162_7006_1_1925

omit g in
@[reducible] noncomputable def ec27162_7006_1_2045 :
    Nat :=
  Nat.add ec27162_7006_1_1848 ec27162_7006_1_1943

omit g in
@[reducible] noncomputable def ec27162_7006_1_2086 :
    Nat :=
  Nat.add ec27162_7006_1_1940 ec27162_7006_1_1969

omit g in
@[reducible] noncomputable def ec27162_7006_1_2126 :
    Nat :=
  Nat.add ec27162_7006_1_1952 ec27162_7006_1_2045

omit g in
theorem ec27162_7006_1_2243 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_596 H K) ec27162_7006_1_1204 → @Eq.{1} Real (ec27162_7006_1_596 H K) (ec27162_7006_1_394 H K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1618 ec27162_7006_1_1204) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2069 A D κ H c B K S (ec27162_7006_1_394 H K) (ec27162_7006_1_596 H K) ec27162_7006_1_1618 ec27162_7006_1_1204 (ec27162_7006_1_2070 A D κ H c B K S (ec27162_7006_1_56 H) (ec27162_7006_1_175 K) ec27162_7006_1_1262 ec27162_7006_1_1298 (ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_787 (ec27162_7006_1_56 H) (ec27162_7006_1_2031 A D κ H c B K S) (ec27162_7006_1_2173 A D κ H c B K S)) (ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_825 (ec27162_7006_1_175 K) (ec27162_7006_1_2048 A D κ H c B K S) (ec27162_7006_1_2157 A D κ H c B K S)))

omit g in
theorem ec27162_7006_1_2313 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1017 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_586) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_586 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1865 H B K) (ec27162_7006_1_2278 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2337 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_1151 B K) ec27162_7006_1_947 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1017 B K) (ec27162_7006_1_1151 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1079 ec27162_7006_1_947) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2072 A D κ H c B K S (ec27162_7006_1_1017 B K) (ec27162_7006_1_1151 B K) ec27162_7006_1_1079 ec27162_7006_1_947 (ec27162_7006_1_2313 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2344 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_906 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_428) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_428 (ec27162_7006_1_906 B) (ec27162_7006_1_1811 H B K) (ec27162_7006_1_2314 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2371 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_87 B ec27162_7006_1_85) ec27162_7006_1_1492 → @Eq.{1} Real (ec27162_7006_1_906 B) (ec27162_7006_1_87 B ec27162_7006_1_85) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1049 ec27162_7006_1_1492) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_906 B) (ec27162_7006_1_87 B ec27162_7006_1_85) ec27162_7006_1_1049 ec27162_7006_1_1492 (ec27162_7006_1_2344 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2373 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_54 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_303) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_303 (ec27162_7006_1_54 B) (ec27162_7006_1_1789 H B K) (ec27162_7006_1_2343 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2375 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_54 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_303) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_303 (ec27162_7006_1_54 B) (ec27162_7006_1_1789 H B K) (ec27162_7006_1_2343 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2395 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_85 ec27162_7006_1_1177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_54 B) ec27162_7006_1_85) (Nat.add ec27162_7006_1_1032 ec27162_7006_1_1177) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_54 B) ec27162_7006_1_85 ec27162_7006_1_1032 ec27162_7006_1_1177 (ec27162_7006_1_2373 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2398 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_497 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_232) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_232 (ec27162_7006_1_497 B K) (ec27162_7006_1_1745 H B K) (ec27162_7006_1_2374 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2419 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_782 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_150) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_150 (ec27162_7006_1_782 H K) (ec27162_7006_1_1689 H B K) (ec27162_7006_1_2397 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2420 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_782 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_150) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_150 (ec27162_7006_1_782 H K) (ec27162_7006_1_1689 H B K) (ec27162_7006_1_2397 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2436 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_596 H K) (ec27162_7006_1_394 H K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1618 ec27162_7006_1_1204) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2243 A D κ H c B K S (ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_778 (ec27162_7006_1_596 H K) (ec27162_7006_1_2003 A D κ H c B K S) (ec27162_7006_1_2191 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2437 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1618 ec27162_7006_1_1204) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2436 A D κ H c B K S (ec27162_7006_1_519 H K (ec27162_7006_1_974 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2440 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_1151 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_55) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_55 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1466 H B K) (ec27162_7006_1_2418 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2442 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1151 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_55) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_55 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1466 H B K) (ec27162_7006_1_2418 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2447 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_47 K) (ec27162_7006_1_54 B))) (Nat.add ec27162_7006_1_1314 ec27162_7006_1_1030) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2070 A D κ H c B K S (ec27162_7006_1_47 K) (ec27162_7006_1_54 B) ec27162_7006_1_1314 ec27162_7006_1_1030 (ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_864 (ec27162_7006_1_47 K) (ec27162_7006_1_2052 A D κ H c B K S) (ec27162_7006_1_2066 A D κ H c B K S)) (ec27162_7006_1_2375 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2467 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1748 ec27162_7006_1_1693) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1748 ec27162_7006_1_1693 Bool.false Bool.false (ec27162_7006_1_2437 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2469 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_1445 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_1445 H B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 60)) (ec27162_7006_1_2441 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2470 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_782 H K)) ec27162_7006_1_970 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K))) (Nat.add ec27162_7006_1_932 ec27162_7006_1_970) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2070 A D κ H c B K S (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K) ec27162_7006_1_932 ec27162_7006_1_970 (ec27162_7006_1_2442 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2476 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_497 B K) ec27162_7006_1_982 → @Eq.{1} Real (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1540 ec27162_7006_1_982) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2069 A D κ H c B K S (ec27162_7006_1_220 B K) (ec27162_7006_1_497 B K) ec27162_7006_1_1540 ec27162_7006_1_982 (ec27162_7006_1_2447 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2546 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_54 B) ec27162_7006_1_85) (Nat.add ec27162_7006_1_1032 ec27162_7006_1_1177) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2395 A D κ H c B K S (ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_738 ec27162_7006_1_85 (ec27162_7006_1_1991 A D κ H c B K S) (ec27162_7006_1_2198 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2553 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_596 H K) (ec27162_7006_1_782 H K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1212 ec27162_7006_1_956) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2072 A D κ H c B K S (ec27162_7006_1_596 H K) (ec27162_7006_1_782 H K) ec27162_7006_1_1212 ec27162_7006_1_956 (ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_778 (ec27162_7006_1_596 H K) (ec27162_7006_1_2003 A D κ H c B K S) (ec27162_7006_1_2191 A D κ H c B K S)) (ec27162_7006_1_2420 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2579 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1096 ec27162_7006_1_1543) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2548 A D κ H c B K S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_7006_1_874 B) B Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right B ec27162_7006_1_759 Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec27162_7006_1_697 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (@Eq.refl.{1} Bool Bool.true)).1 (ec27162_7006_1_2137 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2604 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1212 ec27162_7006_1_956) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2553 A D κ H c B K S (ec27162_7006_1_174 (ec27162_7006_1_515 H K) (ec27162_7006_1_753 H K) (ec27162_7006_1_974 A D κ H c B K g) (ec27162_7006_1_381 (ec27162_7006_1_1347 H K) (Nat.add ec27162_7006_1_788 ec27162_7006_1_743) (ec27162_7006_1_515 H K) (ec27162_7006_1_753 H K) ec27162_7006_1_529 ec27162_7006_1_340 (ec27162_7006_1_1411 H K ec27162_7006_1_117 (ec27162_7006_1_515 H K) (ec27162_7006_1_1091 H K) (ec27162_7006_1_1409 H K)) (ec27162_7006_1_1405 H K (nat_lit 1) (ec27162_7006_1_753 H K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_1914 H K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1401 H K) ec27162_7006_1_788 ec27162_7006_1_743 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_1401 H K) (ec27162_7006_1_515 H K) (ec27162_7006_1_594 H K) ec27162_7006_1_573 ec27162_7006_1_402 (ec27162_7006_1_1405 H K ec27162_7006_1_117 (ec27162_7006_1_515 H K) (ec27162_7006_1_1091 H K) (ec27162_7006_1_1409 H K)) (ec27162_7006_1_1411 H K ec27162_7006_1_27 (ec27162_7006_1_594 H K) (ec27162_7006_1_832 H K) (ec27162_7006_1_1816 H K)) (ec27162_7006_1_517 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1401 H K) (ec27162_7006_1_594 H K) (ec27162_7006_1_753 H K) ec27162_7006_1_465 ec27162_7006_1_301 (ec27162_7006_1_1405 H K ec27162_7006_1_27 (ec27162_7006_1_594 H K) (ec27162_7006_1_832 H K) (ec27162_7006_1_1816 H K)) (ec27162_7006_1_1411 H K (nat_lit 1) (ec27162_7006_1_753 H K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_1914 H K)) (ec27162_7006_1_1335 H K)))))

omit g in
theorem ec27162_7006_1_2628 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1485 ec27162_7006_1_1838) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1485 ec27162_7006_1_1838 Bool.false Bool.false (ec27162_7006_1_2604 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2660 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1017 B K) (ec27162_7006_1_1151 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1079 ec27162_7006_1_947) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2337 A D κ H c B K S (ec27162_7006_1_2440 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2690 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1540 ec27162_7006_1_982) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2476 A D κ H c B K S (ec27162_7006_1_2398 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2694 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K))) (Nat.add ec27162_7006_1_932 ec27162_7006_1_970) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2470 A D κ H c B K S (ec27162_7006_1_2419 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2703 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_1445 H B K) ec27162_7006_1_914 → @Eq.{1} Real (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1396 ec27162_7006_1_914) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2069 A D κ H c B K S (ec27162_7006_1_1428 H B K) (ec27162_7006_1_1445 H B K) ec27162_7006_1_1396 ec27162_7006_1_914 (ec27162_7006_1_2694 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2716 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_906 B) (ec27162_7006_1_87 B ec27162_7006_1_85) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1049 ec27162_7006_1_1492) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2371 A D κ H c B K S (ec27162_7006_1_2546 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2721 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1049 ec27162_7006_1_1492) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2716 A D κ H c B K S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_7006_1_871 B) B Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right B ec27162_7006_1_756 Bool.false (nat_lit 1) (nat_lit 10) ec27162_7006_1_809) (@Eq.refl.{1} Bool Bool.true)).1 (ec27162_7006_1_2137 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2726 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1908 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1684 ec27162_7006_1_1908) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1684 ec27162_7006_1_1908 Bool.false Bool.false (ec27162_7006_1_2721 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2758 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1396 ec27162_7006_1_914) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2703 A D κ H c B K S (ec27162_7006_1_2469 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2912 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1485 ec27162_7006_1_1838) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2628 A D κ H c B K S g

omit g in
theorem ec27162_7006_1_2938 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_662 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1437 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_662 A D κ H c S))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S)) ↦ (ec27162_7006_1_2910 A D κ H c B K S).1 ((ec27162_7006_1_1498 A D κ H c B K S).1 (ec27162_7006_1_2869 H B K) (ec27162_7006_1_2936 A D κ H c S h))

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

@[reducible] noncomputable def ec4053_686_1_333 :
    Nat :=
  ec4053_686_1_213 ec4053_686_1_261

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

@[reducible] noncomputable def ec74239_1547_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec74239_1547_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec74239_1547_1_40 ec74239_1547_1_29 ec74239_1547_1_242

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


