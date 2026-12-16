-- Prove2me | Definitions.hex_87.hex_e1.Def_OAIQ844VE090
-- name    : OAIQ844VE090
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:23:57.259477+00:00
-- url     : https://prove2.me/theorems/87e1f158-8818-58a3-9f3f-3e165efdba15
-- title:
--   Definitions bundle OAIQ844VE090 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 652 declarations of OpenAI's Lean: 446 definitions and 206 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_251`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_329`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_334`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_339`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_341`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_342`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_350`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_352`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_362`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_363`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_370`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_371`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_372`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_378`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_381`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_382` and 406 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_AugmentedDiscrepancy`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/AugmentedDiscrepancy.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`Vojta_Geometry_WittTransition_RationalChart`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/RationalChart.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE056`, `OAIQ844VE058`, `OAIQ844VE059`, `OAIQ844VE060` and `OAIQ844VE066` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE115`, `OAIQ844VE116`, `OAIQ844VE117` and `OAIQ844VE118`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_94.hex_52.Def_OAIQ844VE059
import Definitions.hex_a6.hex_c5.Def_OAIQ844VE060
import Definitions.hex_96.hex_66.Def_OAIQ844VE066

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AugmentedDiscrepancy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-scale discrepancy on jets

Adjoining short rows to a seed gives a polynomial `V` of low weighted degree
that is nonzero at the target. On jets, the difference between `V` and a
multiple of the larger prescribed factor is a combination of terms of low
weighted degree divisible on jets by a smaller factor.

The additional coordinate indexed by `none` gives the digit base `θ`.
-/

section
noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

variable {ι : Type}

/-! ## Sizes and scales -/

variable {B K H : ℝ}

namespace Scale

variable (s : Scale B K H)
include s

lemma one_le_liftBound (ℓ : ℕ) : 1 ≤ liftBound K H ℓ :=
  (one_le_div s.tower_pos |>.mpr s.hH).trans
    (le_add_of_nonneg_left (Real.log_natCast_nonneg _))

end Scale

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

lemma size_nonneg (i) : 0 ≤ a.size i := sizes_nonneg g.Hpos.le _ _

omit g in
@[reducible] noncomputable def ec48127_5092_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898752) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_5092_1_18

omit g in
@[reducible] noncomputable def ec48127_5092_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_5092_1_33

omit g in
@[reducible] noncomputable def ec48127_5092_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) ec48127_5092_1_8

omit g in
@[reducible] noncomputable def ec48127_5092_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_5092_1_19

omit g in
@[reducible] noncomputable def ec48127_5092_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) ec48127_5092_1_14

omit g in
@[reducible] noncomputable def ec48127_5092_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_5092_1_24

omit g in
@[reducible] noncomputable def ec48127_5092_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_5092_1_22

omit g in
@[reducible] noncomputable def ec48127_5092_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_5092_1_32

omit g in
@[reducible] noncomputable def ec48127_5092_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_5092_1_13

omit g in
@[reducible] noncomputable def ec48127_5092_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_3

omit g in
@[reducible] noncomputable def ec48127_5092_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_5092_1_25

omit g in
@[reducible] noncomputable def ec48127_5092_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_5092_1_7

omit g in
@[reducible] noncomputable def ec48127_5092_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_5092_1_11

omit g in
@[reducible] noncomputable def ec48127_5092_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_5092_1_4

omit g in
@[reducible] noncomputable def ec48127_5092_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898752) ec48127_5092_1_6

omit g in
@[reducible] noncomputable def ec48127_5092_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_5092_1_27

omit g in
@[reducible] noncomputable def ec48127_5092_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_77

omit g in
@[reducible] noncomputable def ec48127_5092_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_77

omit g in
@[reducible] noncomputable def ec48127_5092_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_5092_1_70

omit g in
@[reducible] noncomputable def ec48127_5092_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_5092_1_47

omit g in
@[reducible] noncomputable def ec48127_5092_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_5092_1_48

omit g in
@[reducible] noncomputable def ec48127_5092_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_5092_1_69

omit g in
@[reducible] noncomputable def ec48127_5092_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_5092_1_79

omit g in
@[reducible] noncomputable def ec48127_5092_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_5092_1_65

omit g in
@[reducible] noncomputable def ec48127_5092_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_5092_1_54

omit g in
@[reducible] noncomputable def ec48127_5092_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_5092_1_62

omit g in
@[reducible] noncomputable def ec48127_5092_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_5092_1_73

omit g in
@[reducible] noncomputable def ec48127_5092_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_68

omit g in
@[reducible] noncomputable def ec48127_5092_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) ec48127_5092_1_55

omit g in
@[reducible] noncomputable def ec48127_5092_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_5092_1_60

omit g in
@[reducible] noncomputable def ec48127_5092_1_124 :
    Nat :=
  ec48127_5092_1_88 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_126 :
    Nat :=
  ec48127_5092_1_92 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_119

omit g in
@[reducible] noncomputable def ec48127_5092_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121

omit g in
@[reducible] noncomputable def ec48127_5092_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_100

omit g in
@[reducible] noncomputable def ec48127_5092_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_119

omit g in
@[reducible] noncomputable def ec48127_5092_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_121

omit g in
@[reducible] noncomputable def ec48127_5092_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_106

omit g in
@[reducible] noncomputable def ec48127_5092_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_106

omit g in
@[reducible] noncomputable def ec48127_5092_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_100

omit g in
@[reducible] noncomputable def ec48127_5092_1_163 :
    Nat :=
  ec48127_5092_1_142 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_164 :
    Nat :=
  ec48127_5092_1_146 (nat_lit 1)

omit g in
theorem ec48127_5092_1_165 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_121) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec48127_5092_1_121

omit g in
@[reducible] noncomputable def ec48127_5092_1_166 :
    Nat :=
  ec48127_5092_1_131 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_168 :
    Nat :=
  ec48127_5092_1_134 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_5092_1_98

omit g in
theorem ec48127_5092_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_121) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec48127_5092_1_121

omit g in
theorem ec48127_5092_1_178 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_121) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec48127_5092_1_121 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec48127_5092_1_121

omit g in
@[reducible] noncomputable def ec48127_5092_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_5092_1_104

omit g in
@[reducible] noncomputable def ec48127_5092_1_180 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_5092_1_124

omit g in
@[reducible] noncomputable def ec48127_5092_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_5092_1_114

omit g in
@[reducible] noncomputable def ec48127_5092_1_185 :
    Nat :=
  ec48127_5092_1_127 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_115

omit g in
@[reducible] noncomputable def ec48127_5092_1_191 :
    Nat :=
  ec48127_5092_1_92 ec48127_5092_1_6

omit g in
@[reducible] noncomputable def ec48127_5092_1_199 :
    Nat :=
  ec48127_5092_1_130 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_201 :
    Nat :=
  ec48127_5092_1_88 ec48127_5092_1_6

omit g in
@[reducible] noncomputable def ec48127_5092_1_202 :
    Nat :=
  ec48127_5092_1_135 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_205 :
    Nat :=
  Nat.mul (nat_lit 42949672891279474687) ec48127_5092_1_126

omit g in
theorem ec48127_5092_1_211 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_121), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 s ec48127_5092_1_121 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec48127_5092_1_121

omit g in
@[reducible] noncomputable def ec48127_5092_1_213 :
    Nat :=
  ec48127_5092_1_155 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_214 :
    Nat → Nat :=
  Nat.add ec48127_5092_1_202

omit g in
@[reducible] noncomputable def ec48127_5092_1_225 :
    Nat :=
  Nat.mul (nat_lit 655359998951424) ec48127_5092_1_213

omit g in
@[reducible] noncomputable def ec48127_5092_1_230 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_5092_1_166

omit g in
@[reducible] noncomputable def ec48127_5092_1_232 :
    Nat :=
  ec48127_5092_1_131 ec48127_5092_1_33

omit g in
@[reducible] noncomputable def ec48127_5092_1_235 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_5092_1_164

omit g in
@[reducible] noncomputable def ec48127_5092_1_236 :
    Nat :=
  ec48127_5092_1_142 ec48127_5092_1_19

omit g in
@[reducible] noncomputable def ec48127_5092_1_246 :
    Nat :=
  ec48127_5092_1_130 ec48127_5092_1_10

omit g in
@[reducible] noncomputable def ec48127_5092_1_247 :
    Nat :=
  ec48127_5092_1_127 ec48127_5092_1_14

omit g in
@[reducible] noncomputable def ec48127_5092_1_261 :
    Nat :=
  Nat.mul (nat_lit 42949672891279474688) ec48127_5092_1_185

omit g in
@[reducible] noncomputable def ec48127_5092_1_265 :
    Nat :=
  ec48127_5092_1_135 ec48127_5092_1_10

omit g in
@[reducible] noncomputable def ec48127_5092_1_271 :
    Nat :=
  ec48127_5092_1_134 ec48127_5092_1_14

omit g in
@[reducible] noncomputable def ec48127_5092_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_186

omit g in
@[reducible] noncomputable def ec48127_5092_1_282 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_5092_1_163

omit g in
@[reducible] noncomputable def ec48127_5092_1_285 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42949672891279474685)) ec48127_5092_1_180

omit g in
@[reducible] noncomputable def ec48127_5092_1_286 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42949672891279474686)) ec48127_5092_1_180

omit g in
@[reducible] noncomputable def ec48127_5092_1_291 :
    Nat :=
  ec48127_5092_1_135 ec48127_5092_1_50

omit g in
@[reducible] noncomputable def ec48127_5092_1_293 :
    Nat :=
  ec48127_5092_1_134 ec48127_5092_1_55

omit g in
@[reducible] noncomputable def ec48127_5092_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_272

omit g in
@[reducible] noncomputable def ec48127_5092_1_302 :
    Nat :=
  ec48127_5092_1_142 ec48127_5092_1_54

omit g in
@[reducible] noncomputable def ec48127_5092_1_309 :
    Nat :=
  ec48127_5092_1_146 ec48127_5092_1_54

omit g in
@[reducible] noncomputable def ec48127_5092_1_313 :
    Nat :=
  ec48127_5092_1_130 ec48127_5092_1_50

omit g in
@[reducible] noncomputable def ec48127_5092_1_314 :
    Nat :=
  ec48127_5092_1_155 ec48127_5092_1_48

omit g in
@[reducible] noncomputable def ec48127_5092_1_315 :
    Nat :=
  ec48127_5092_1_131 ec48127_5092_1_48

omit g in
@[reducible] noncomputable def ec48127_5092_1_337 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_5092_1_314

omit g in
@[reducible] noncomputable def ec48127_5092_1_341 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_5092_1_309

omit g in
@[reducible] noncomputable def ec48127_5092_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_295

omit g in
@[reducible] noncomputable def ec48127_5092_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_344

omit g in
@[reducible] noncomputable def ec48127_5092_1_366 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_5092_1_19) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) ec48127_5092_1_19 (Real.exp K) ec48127_5092_1_277

omit g in
@[reducible] noncomputable def ec48127_5092_1_367 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_5092_1_33) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) ec48127_5092_1_33 (ec48127_5092_1_30 K) ec48127_5092_1_257

omit g in
@[reducible] noncomputable def ec48127_5092_1_368 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Real) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_120 B K H a Real.instAddCommMonoid (ec48127_5092_1_240 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_358

omit g in
@[reducible] noncomputable def ec48127_5092_1_371 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_16) :=
  fun (K : Real) ↦ ec48127_5092_1_57 (ec48127_5092_1_17 K) ec48127_5092_1_231

omit g in
@[reducible] noncomputable def ec48127_5092_1_376 :
    Nat :=
  Nat.add ec48127_5092_1_205 ec48127_5092_1_201

omit g in
@[reducible] noncomputable def ec48127_5092_1_377 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_16) :=
  fun (B : Real) ↦ ec48127_5092_1_57 (ec48127_5092_1_2 B) ec48127_5092_1_231

omit g in
@[reducible] noncomputable def ec48127_5092_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_5092_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec48127_5092_1_22 ec48127_5092_1_45 ec48127_5092_1_264

omit g in
@[reducible] noncomputable def ec48127_5092_1_379 :
    Nat → Nat :=
  Nat.add ec48127_5092_1_376

omit g in
@[reducible] noncomputable def ec48127_5092_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_5092_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_5092_1_11 ec48127_5092_1_44 ec48127_5092_1_224

omit g in
@[reducible] noncomputable def ec48127_5092_1_381 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ @Fintype.card.{0} (Fin (ec48127_5092_1_75 B K H a i)) (Fin.fintype (ec48127_5092_1_75 B K H a i))

omit g in
@[reducible] noncomputable def ec48127_5092_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_370

omit g in
@[reducible] noncomputable def ec48127_5092_1_388 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_222 (ec48127_5092_1_263 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_389 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ ec48127_5092_1_222 (ec48127_5092_1_75 B K H a x)

omit g in
@[reducible] noncomputable def ec48127_5092_1_390 :
    Nat :=
  Nat.add ec48127_5092_1_313 ec48127_5092_1_199

omit g in
@[reducible] noncomputable def ec48127_5092_1_393 :
    Nat :=
  Nat.add ec48127_5092_1_293 ec48127_5092_1_168

omit g in
@[reducible] noncomputable def ec48127_5092_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_385

omit g in
@[reducible] noncomputable def ec48127_5092_1_397 :
    Nat :=
  Nat.add ec48127_5092_1_261 ec48127_5092_1_271

omit g in
@[reducible] noncomputable def ec48127_5092_1_398 :
    Nat :=
  Nat.add ec48127_5092_1_236 ec48127_5092_1_282

omit g in
@[reducible] noncomputable def ec48127_5092_1_399 :
    Nat :=
  ec48127_5092_1_214 ec48127_5092_1_313

omit g in
@[reducible] noncomputable def ec48127_5092_1_401 :
    Nat :=
  Nat.add ec48127_5092_1_232 ec48127_5092_1_230

omit g in
@[reducible] noncomputable def ec48127_5092_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_5092_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_5092_1_13 ec48127_5092_1_133 ec48127_5092_1_255

omit g in
@[reducible] noncomputable def ec48127_5092_1_404 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_5092_1_25) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec48127_5092_1_25 (ec48127_5092_1_198 B K) ec48127_5092_1_233

omit g in
@[reducible] noncomputable def ec48127_5092_1_405 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Real) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_120 B K H a ec48127_5092_1_107 (ec48127_5092_1_240 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_395

omit g in
@[reducible] noncomputable def ec48127_5092_1_408 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_10) :=
  fun (B K : Real) ↦ ec48127_5092_1_72 (ec48127_5092_1_198 B K) ec48127_5092_1_274

omit g in
@[reducible] noncomputable def ec48127_5092_1_411 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_5092_1_27) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) ec48127_5092_1_27 (ec48127_5092_1_198 B K) ec48127_5092_1_243

omit g in
@[reducible] noncomputable def ec48127_5092_1_412 :
    Nat :=
  Nat.add ec48127_5092_1_225 ec48127_5092_1_315

omit g in
@[reducible] noncomputable def ec48127_5092_1_414 :
    Nat :=
  Nat.add ec48127_5092_1_235 ec48127_5092_1_302

omit g in
@[reducible] noncomputable def ec48127_5092_1_415 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) ec48127_5092_1_8) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) ec48127_5092_1_8 (ec48127_5092_1_198 B K) ec48127_5092_1_267

omit g in
@[reducible] noncomputable def ec48127_5092_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_406

omit g in
@[reducible] noncomputable def ec48127_5092_1_417 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ ec48127_5092_1_387 B K

omit g in
@[reducible] noncomputable def ec48127_5092_1_422 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_5092_1_7) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) ec48127_5092_1_7 (ec48127_5092_1_262 B K) ec48127_5092_1_258

omit g in
@[reducible] noncomputable def ec48127_5092_1_426 :
    Nat :=
  ec48127_5092_1_5 ec48127_5092_1_412

omit g in
@[reducible] noncomputable def ec48127_5092_1_427 :
    Nat :=
  ec48127_5092_1_5 ec48127_5092_1_414

omit g in
@[reducible] noncomputable def ec48127_5092_1_428 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_56) :=
  fun (B K : Real) ↦ ec48127_5092_1_125 (ec48127_5092_1_2 B) (ec48127_5092_1_371 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_416

omit g in
@[reducible] noncomputable def ec48127_5092_1_431 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_5092_1_54) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) ec48127_5092_1_54 (ec48127_5092_1_38 K) (ec48127_5092_1_366 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_437 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_5092_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec48127_5092_1_62 ec48127_5092_1_42 ec48127_5092_1_378

omit g in
@[reducible] noncomputable def ec48127_5092_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_430

omit g in
@[reducible] noncomputable def ec48127_5092_1_441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_5092_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_5092_1_73 ec48127_5092_1_41 ec48127_5092_1_380

omit g in
@[reducible] noncomputable def ec48127_5092_1_442 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_5092_1_48) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) ec48127_5092_1_48 (ec48127_5092_1_59 K) (ec48127_5092_1_367 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_443 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ ec48127_5092_1_222 (@Fintype.card.{0} (Fin (ec48127_5092_1_75 B K H a x)) (Fin.fintype (ec48127_5092_1_75 B K H a x)))

omit g in
@[reducible] noncomputable def ec48127_5092_1_445 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_438

omit g in
@[reducible] noncomputable def ec48127_5092_1_447 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438

omit g in
@[reducible] noncomputable def ec48127_5092_1_449 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_453 :
    Nat :=
  ec48127_5092_1_445 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_458 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_368 B K H a (ec48127_5092_1_328 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_459 :
    Nat :=
  ec48127_5092_1_447 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_464 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_3

omit g in
@[reducible] noncomputable def ec48127_5092_1_465 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_5092_1_459

omit g in
@[reducible] noncomputable def ec48127_5092_1_466 :
    Nat :=
  Nat.add ec48127_5092_1_247 ec48127_5092_1_393

omit g in
@[reducible] noncomputable def ec48127_5092_1_467 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_3

omit g in
@[reducible] noncomputable def ec48127_5092_1_468 :
    Nat :=
  Nat.add ec48127_5092_1_265 ec48127_5092_1_390

omit g in
@[reducible] noncomputable def ec48127_5092_1_469 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Fintype.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Sigma.instFintype.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i)) (ec48127_5092_1_287 B K H a) (ec48127_5092_1_49 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_473 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_5092_1_459

omit g in
@[reducible] noncomputable def ec48127_5092_1_474 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48127_5092_1_453

omit g in
@[reducible] noncomputable def ec48127_5092_1_475 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_5092_1_459

omit g in
@[reducible] noncomputable def ec48127_5092_1_479 :
    Nat :=
  Nat.mul (nat_lit 1) ec48127_5092_1_464

omit g in
@[reducible] noncomputable def ec48127_5092_1_480 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_5092_1_467

omit g in
@[reducible] noncomputable def ec48127_5092_1_481 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_68

omit g in
@[reducible] noncomputable def ec48127_5092_1_482 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_68

omit g in
@[reducible] noncomputable def ec48127_5092_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_3 ec48127_5092_1_384 ec48127_5092_1_237

omit g in
@[reducible] noncomputable def ec48127_5092_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_5092_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec48127_5092_1_32 ec48127_5092_1_384 ec48127_5092_1_268

omit g in
@[reducible] noncomputable def ec48127_5092_1_485 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_5092_1_70) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) ec48127_5092_1_70 (ec48127_5092_1_17 K) (ec48127_5092_1_422 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_5092_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec48127_5092_1_18 ec48127_5092_1_384 ec48127_5092_1_248

omit g in
@[reducible] noncomputable def ec48127_5092_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_5092_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec48127_5092_1_24 ec48127_5092_1_384 ec48127_5092_1_253

omit g in
theorem ec48127_5092_1_488 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_106 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_490 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_5092_1_161 (ec48127_5092_1_428 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_492 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)

omit g in
theorem ec48127_5092_1_493 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) ec48127_5092_1_106 (ec48127_5092_1_431 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)

omit g in
theorem ec48127_5092_1_495 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)

omit g in
theorem ec48127_5092_1_496 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_106 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_498 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1980704061473102629006019133439)) ec48127_5092_1_475

omit g in
@[reducible] noncomputable def ec48127_5092_1_501 :
    Nat :=
  Nat.add ec48127_5092_1_341 ec48127_5092_1_398

omit g in
@[reducible] noncomputable def ec48127_5092_1_502 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_115

omit g in
@[reducible] noncomputable def ec48127_5092_1_504 :
    Nat :=
  Nat.add ec48127_5092_1_337 ec48127_5092_1_401

omit g in
@[reducible] noncomputable def ec48127_5092_1_505 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec48127_5092_1_80 B K H a Nat Nat.instAddCommMonoid (ec48127_5092_1_240 B K H a) (ec48127_5092_1_381 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_506 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_115

omit g in
theorem ec48127_5092_1_507 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_492 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_492 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_492 K)

omit g in
theorem ec48127_5092_1_510 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) ec48127_5092_1_100 (ec48127_5092_1_442 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)

omit g in
theorem ec48127_5092_1_511 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_100 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)

omit g in
theorem ec48127_5092_1_513 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)

omit g in
theorem ec48127_5092_1_515 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_100 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_516 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437

omit g in
@[reducible] noncomputable def ec48127_5092_1_521 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_186

omit g in
@[reducible] noncomputable def ec48127_5092_1_522 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_186

omit g in
theorem ec48127_5092_1_524 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_516 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_516 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_516 K)

omit g in
theorem ec48127_5092_1_526 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_516 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_516 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_516 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_516 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_528 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_272

omit g in
@[reducible] noncomputable def ec48127_5092_1_529 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_272

omit g in
@[reducible] noncomputable def ec48127_5092_1_530 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_5092_1_79) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) ec48127_5092_1_79 (ec48127_5092_1_262 B K) (ec48127_5092_1_411 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_533 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484

omit g in
@[reducible] noncomputable def ec48127_5092_1_535 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_5092_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_5092_1_114 ec48127_5092_1_45 ec48127_5092_1_441

omit g in
@[reducible] noncomputable def ec48127_5092_1_537 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_295

omit g in
@[reducible] noncomputable def ec48127_5092_1_539 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_295

omit g in
@[reducible] noncomputable def ec48127_5092_1_540 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_368 B K H a (ec48127_5092_1_417 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_541 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_405 B K H a (ec48127_5092_1_389 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_543 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_344

omit g in
@[reducible] noncomputable def ec48127_5092_1_545 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_344

omit g in
@[reducible] noncomputable def ec48127_5092_1_546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_5092_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec48127_5092_1_47 ec48127_5092_1_41 ec48127_5092_1_486

omit g in
@[reducible] noncomputable def ec48127_5092_1_547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_5092_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec48127_5092_1_60 ec48127_5092_1_42 ec48127_5092_1_487

omit g in
@[reducible] noncomputable def ec48127_5092_1_549 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_5092_1_98) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) ec48127_5092_1_98 (ec48127_5092_1_2 B) (ec48127_5092_1_485 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_550 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_358

omit g in
@[reducible] noncomputable def ec48127_5092_1_551 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_358

omit g in
@[reducible] noncomputable def ec48127_5092_1_552 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_5092_1_545

omit g in
@[reducible] noncomputable def ec48127_5092_1_554 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_370

omit g in
@[reducible] noncomputable def ec48127_5092_1_555 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_123 (ec48127_5092_1_505 B K H a) ec48127_5092_1_78

omit g in
@[reducible] noncomputable def ec48127_5092_1_557 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_370

omit g in
@[reducible] noncomputable def ec48127_5092_1_558 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_5092_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_5092_1_65 ec48127_5092_1_384 ec48127_5092_1_402

omit g in
@[reducible] noncomputable def ec48127_5092_1_563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_5092_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec48127_5092_1_4 ec48127_5092_1_477 ec48127_5092_1_275

omit g in
@[reducible] noncomputable def ec48127_5092_1_564 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_567 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_385

omit g in
@[reducible] noncomputable def ec48127_5092_1_570 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_5092_1_554

omit g in
@[reducible] noncomputable def ec48127_5092_1_572 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_330 (ec48127_5092_1_353 B K H a) (ec48127_5092_1_387 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_574 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_385

omit g in
@[reducible] noncomputable def ec48127_5092_1_575 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Fintype.{0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @instFintypeOption.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i)) (ec48127_5092_1_469 B K H a)

omit g in
theorem ec48127_5092_1_576 :
    ∀ (K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_492 K) ec48127_5092_1_84 ec48127_5092_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_492 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_5092_1_84) (Nat.mul n ec48127_5092_1_163) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_492 K) ec48127_5092_1_84 ec48127_5092_1_163

omit g in
@[reducible] noncomputable def ec48127_5092_1_577 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_50) :=
  fun (B K : Real) ↦ ec48127_5092_1_111 (ec48127_5092_1_387 B K) (ec48127_5092_1_408 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_578 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Fintype.card.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i)) (ec48127_5092_1_469 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_16) :=
  ec48127_5092_1_57 ec48127_5092_1_499 ec48127_5092_1_231

omit g in
@[reducible] noncomputable def ec48127_5092_1_580 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec48127_5092_1_69) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec48127_5092_1_69 (ec48127_5092_1_387 B K) (ec48127_5092_1_404 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_582 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_395

omit g in
@[reducible] noncomputable def ec48127_5092_1_583 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_395

omit g in
@[reducible] noncomputable def ec48127_5092_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535

omit g in
theorem ec48127_5092_1_588 :
    ∀ (K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_516 K) ec48127_5092_1_84 ec48127_5092_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_516 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_5092_1_84) (Nat.mul n ec48127_5092_1_166) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_516 K) ec48127_5092_1_84 ec48127_5092_1_166

omit g in
@[reducible] noncomputable def ec48127_5092_1_591 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_405 B K H a (ec48127_5092_1_443 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_604 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_406

omit g in
@[reducible] noncomputable def ec48127_5092_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547

omit g in
@[reducible] noncomputable def ec48127_5092_1_606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546

omit g in
@[reducible] noncomputable def ec48127_5092_1_607 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_406

omit g in
@[reducible] noncomputable def ec48127_5092_1_608 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_68) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_68 (ec48127_5092_1_331 B K H a) ec48127_5092_1_483

omit g in
@[reducible] noncomputable def ec48127_5092_1_614 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_5092_1_607

omit g in
@[reducible] noncomputable def ec48127_5092_1_617 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_40 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec48127_5092_1_26)))) (ec48127_5092_1_388 B K H a) (ec48127_5092_1_387 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_618 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563

omit g in
@[reducible] noncomputable def ec48127_5092_1_620 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_416

omit g in
@[reducible] noncomputable def ec48127_5092_1_621 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_416

omit g in
@[reducible] noncomputable def ec48127_5092_1_622 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_627 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_5092_1_620

omit g in
@[reducible] noncomputable def ec48127_5092_1_631 :
    Nat :=
  ec48127_5092_1_445 ec48127_5092_1_430

omit g in
@[reducible] noncomputable def ec48127_5092_1_633 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_5092_1_617 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_634 :
    Nat :=
  ec48127_5092_1_447 ec48127_5092_1_430

omit g in
@[reducible] noncomputable def ec48127_5092_1_635 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_644 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_5092_1_184 (ec48127_5092_1_577 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_647 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_56) :=
  fun (B : Real) ↦ ec48127_5092_1_125 ec48127_5092_1_499 (ec48127_5092_1_377 B)

omit g in
@[reducible] noncomputable def ec48127_5092_1_648 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_364 (ec48127_5092_1_541 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_649 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_112 (ec48127_5092_1_540 B K H a) ec48127_5092_1_284

omit g in
@[reducible] noncomputable def ec48127_5092_1_650 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_56) :=
  ec48127_5092_1_125 ec48127_5092_1_44 ec48127_5092_1_579

omit g in
@[reducible] noncomputable def ec48127_5092_1_651 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_5092_1_104) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_5092_1_104 (ec48127_5092_1_38 K) ec48127_5092_1_558

omit g in
@[reducible] noncomputable def ec48127_5092_1_652 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_617 B K H a) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_653 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_123 (ec48127_5092_1_578 B K H a) ec48127_5092_1_78

omit g in
@[reducible] noncomputable def ec48127_5092_1_655 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_115) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_115 B (ec48127_5092_1_608 B K H a)

omit g in
theorem ec48127_5092_1_657 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_5092_1_617 B K H a) ec48127_5092_1_284) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_617 B K H a) ec48127_5092_1_284) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48127_5092_1_617 B K H a) ec48127_5092_1_284

omit g in
@[reducible] noncomputable def ec48127_5092_1_658 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec48127_5092_1_161 (ec48127_5092_1_647 B)

omit g in
@[reducible] noncomputable def ec48127_5092_1_659 :
    Nat :=
  Nat.add ec48127_5092_1_480 ec48127_5092_1_465

omit g in
@[reducible] noncomputable def ec48127_5092_1_663 :
    Nat :=
  Nat.add ec48127_5092_1_481 ec48127_5092_1_473

omit g in
@[reducible] noncomputable def ec48127_5092_1_665 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_364 (ec48127_5092_1_591 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec48127_5092_1_161 ec48127_5092_1_650

omit g in
@[reducible] noncomputable def ec48127_5092_1_676 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898752) ec48127_5092_1_6) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898752) ec48127_5092_1_6 (ec48127_5092_1_617 B K H a) ec48127_5092_1_281

omit g in
@[reducible] noncomputable def ec48127_5092_1_678 :
    Nat :=
  Nat.add ec48127_5092_1_506 ec48127_5092_1_473

omit g in
@[reducible] noncomputable def ec48127_5092_1_680 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_648 B K H a ec48127_5092_1_284

omit g in
@[reducible] noncomputable def ec48127_5092_1_681 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_683 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2147483647)) ec48127_5092_1_659

omit g in
@[reducible] noncomputable def ec48127_5092_1_686 :
    Nat :=
  Nat.add ec48127_5092_1_482 ec48127_5092_1_506

omit g in
@[reducible] noncomputable def ec48127_5092_1_688 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_364 (ec48127_5092_1_167 (ec48127_5092_1_505 B K H a)) ec48127_5092_1_284

omit g in
@[reducible] noncomputable def ec48127_5092_1_689 :
    Nat :=
  Nat.add ec48127_5092_1_522 ec48127_5092_1_473

omit g in
@[reducible] noncomputable def ec48127_5092_1_695 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_112 (ec48127_5092_1_617 B K H a) ec48127_5092_1_284

omit g in
@[reducible] noncomputable def ec48127_5092_1_696 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_186) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_186 K (ec48127_5092_1_655 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_697 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_5092_1_695 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_698 :
    Nat :=
  ec48127_5092_1_1 ec48127_5092_1_686

omit g in
@[reducible] noncomputable def ec48127_5092_1_699 :
    Nat :=
  Nat.add ec48127_5092_1_502 ec48127_5092_1_522

omit g in
@[reducible] noncomputable def ec48127_5092_1_700 :
    Nat :=
  Nat.add ec48127_5092_1_539 ec48127_5092_1_473

omit g in
@[reducible] noncomputable def ec48127_5092_1_701 :
    Nat :=
  Nat.add ec48127_5092_1_474 ec48127_5092_1_539

omit g in
theorem ec48127_5092_1_702 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_77 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)

omit g in
theorem ec48127_5092_1_703 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)

omit g in
theorem ec48127_5092_1_704 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_77 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_705 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)

omit g in
theorem ec48127_5092_1_706 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_705 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_705 B K H a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_705 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_707 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182324)) ec48127_5092_1_701

omit g in
@[reducible] noncomputable def ec48127_5092_1_708 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799)) ec48127_5092_1_699

omit g in
@[reducible] noncomputable def ec48127_5092_1_709 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_665 B K H a ec48127_5092_1_284

omit g in
@[reducible] noncomputable def ec48127_5092_1_710 :
    Nat :=
  Nat.add ec48127_5092_1_551 ec48127_5092_1_479

omit g in
@[reducible] noncomputable def ec48127_5092_1_713 :
    Nat :=
  Nat.add ec48127_5092_1_521 ec48127_5092_1_543

omit g in
@[reducible] noncomputable def ec48127_5092_1_714 :
    Nat :=
  Nat.add ec48127_5092_1_537 ec48127_5092_1_529

omit g in
@[reducible] noncomputable def ec48127_5092_1_716 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199)) ec48127_5092_1_713

omit g in
@[reducible] noncomputable def ec48127_5092_1_717 :
    Nat :=
  ec48127_5092_1_29 ec48127_5092_1_714

omit g in
@[reducible] noncomputable def ec48127_5092_1_718 :
    Nat :=
  Nat.add ec48127_5092_1_583 ec48127_5092_1_479

omit g in
@[reducible] noncomputable def ec48127_5092_1_720 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_10) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_72 (ec48127_5092_1_695 B K H a) ec48127_5092_1_274

omit g in
@[reducible] noncomputable def ec48127_5092_1_721 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) ec48127_5092_1_14) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) ec48127_5092_1_14 (ec48127_5092_1_695 B K H a) ec48127_5092_1_241

omit g in
@[reducible] noncomputable def ec48127_5092_1_722 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_272) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_272 (ec48127_5092_1_59 K) (ec48127_5092_1_696 B K H a)

omit g in
theorem ec48127_5092_1_723 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) ec48127_5092_1_376 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.add ec48127_5092_1_376 l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_705 B K H a) ec48127_5092_1_376

omit g in
theorem ec48127_5092_1_725 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) ec48127_5092_1_54 (ec48127_5092_1_366 K) :=
  fun (K : Real) ↦ ec48127_5092_1_495 K ec48127_5092_1_54 (ec48127_5092_1_38 K) (ec48127_5092_1_366 K) (ec48127_5092_1_493 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_726 :
    Nat :=
  Nat.add ec48127_5092_1_528 ec48127_5092_1_634

omit g in
@[reducible] noncomputable def ec48127_5092_1_727 :
    Nat :=
  Nat.add ec48127_5092_1_557 ec48127_5092_1_574

omit g in
@[reducible] noncomputable def ec48127_5092_1_728 :
    Nat :=
  ec48127_5092_1_29 ec48127_5092_1_726

omit g in
theorem ec48127_5092_1_730 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) ec48127_5092_1_48 (ec48127_5092_1_367 K) :=
  fun (K : Real) ↦ ec48127_5092_1_513 K ec48127_5092_1_48 (ec48127_5092_1_59 K) (ec48127_5092_1_367 K) (ec48127_5092_1_510 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_731 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_295) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_295 (Real.exp K) (ec48127_5092_1_722 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_732 :
    Nat :=
  Nat.add ec48127_5092_1_604 ec48127_5092_1_621

omit g in
@[reducible] noncomputable def ec48127_5092_1_734 :
    Nat :=
  Nat.add ec48127_5092_1_570 ec48127_5092_1_663

omit g in
@[reducible] noncomputable def ec48127_5092_1_736 :
    Nat :=
  ec48127_5092_1_1 ec48127_5092_1_734

omit g in
@[reducible] noncomputable def ec48127_5092_1_737 :
    Nat :=
  Nat.add ec48127_5092_1_552 ec48127_5092_1_700

omit g in
@[reducible] noncomputable def ec48127_5092_1_738 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec48127_5092_1_737

omit g in
@[reducible] noncomputable def ec48127_5092_1_739 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_344) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_344 (ec48127_5092_1_38 K) (ec48127_5092_1_731 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_740 :
    Nat :=
  Nat.add ec48127_5092_1_627 ec48127_5092_1_678

omit g in
@[reducible] noncomputable def ec48127_5092_1_741 :
    Nat :=
  Nat.add ec48127_5092_1_614 ec48127_5092_1_689

omit g in
@[reducible] noncomputable def ec48127_5092_1_742 :
    Nat :=
  ec48127_5092_1_1 ec48127_5092_1_740

omit g in
@[reducible] noncomputable def ec48127_5092_1_743 :
    Nat :=
  ec48127_5092_1_1 ec48127_5092_1_741

omit g in
@[reducible] noncomputable def ec48127_5092_1_745 :
    Nat :=
  Nat.add ec48127_5092_1_567 ec48127_5092_1_718

omit g in
@[reducible] noncomputable def ec48127_5092_1_746 :
    Nat :=
  Nat.add ec48127_5092_1_631 ec48127_5092_1_710

omit g in
@[reducible] noncomputable def ec48127_5092_1_747 :
    Nat :=
  ec48127_5092_1_29 ec48127_5092_1_745

omit g in
@[reducible] noncomputable def ec48127_5092_1_748 :
    Nat :=
  ec48127_5092_1_29 ec48127_5092_1_746

omit g in
@[reducible] noncomputable def ec48127_5092_1_750 :
    Nat :=
  Nat.add ec48127_5092_1_550 ec48127_5092_1_727

omit g in
@[reducible] noncomputable def ec48127_5092_1_751 :
    Nat :=
  Nat.add ec48127_5092_1_683 ec48127_5092_1_698

omit g in
theorem ec48127_5092_1_752 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) ec48127_5092_1_19 ec48127_5092_1_277 :=
  fun (K : Real) ↦ ec48127_5092_1_495 K ec48127_5092_1_19 (Real.exp K) ec48127_5092_1_277 (ec48127_5092_1_725 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_754 :
    Nat :=
  ec48127_5092_1_29 ec48127_5092_1_750

omit g in
@[reducible] noncomputable def ec48127_5092_1_755 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) ec48127_5092_1_55) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) ec48127_5092_1_55 (ec48127_5092_1_617 B K H a) (ec48127_5092_1_721 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_756 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_50) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_111 (ec48127_5092_1_617 B K H a) (ec48127_5092_1_720 B K H a)

omit g in
theorem ec48127_5092_1_759 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) ec48127_5092_1_33 ec48127_5092_1_257 :=
  fun (K : Real) ↦ ec48127_5092_1_513 K ec48127_5092_1_33 (ec48127_5092_1_30 K) ec48127_5092_1_257 (ec48127_5092_1_730 K)

omit g in
theorem ec48127_5092_1_763 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_165 (ec48127_5092_1_756 B K H a)

omit g in
theorem ec48127_5092_1_764 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_211 (ec48127_5092_1_756 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_765 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_184 (ec48127_5092_1_756 B K H a)

omit g in
theorem ec48127_5092_1_766 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_119 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)

omit g in
theorem ec48127_5092_1_767 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_119 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)

omit g in
theorem ec48127_5092_1_768 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_172 (ec48127_5092_1_756 B K H a)

omit g in
theorem ec48127_5092_1_770 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)

omit g in
theorem ec48127_5092_1_771 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_772 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_773 :
    Nat :=
  Nat.add ec48127_5092_1_582 ec48127_5092_1_732

omit g in
@[reducible] noncomputable def ec48127_5092_1_774 :
    Nat :=
  ec48127_5092_1_29 ec48127_5092_1_773

omit g in
@[reducible] noncomputable def ec48127_5092_1_775 :
    Nat :=
  Nat.add ec48127_5092_1_708 ec48127_5092_1_717

omit g in
@[reducible] noncomputable def ec48127_5092_1_778 :
    Nat :=
  Nat.add ec48127_5092_1_747 ec48127_5092_1_498

omit g in
@[reducible] noncomputable def ec48127_5092_1_779 :
    Nat :=
  Nat.add ec48127_5092_1_716 ec48127_5092_1_728

omit g in
theorem ec48127_5092_1_780 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_106 (nat_lit 1)) :=
  fun (K : Real) ↦ ec48127_5092_1_488 K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000262148)) (ec48127_5092_1_752 K)

omit g in
theorem ec48127_5092_1_784 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_100 (nat_lit 1)) :=
  fun (K : Real) ↦ ec48127_5092_1_515 K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565122355204)) (ec48127_5092_1_759 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_786 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_358) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_358 (ec48127_5092_1_633 B K H a) (ec48127_5092_1_739 B K H a)

omit g in
theorem ec48127_5092_1_789 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a) ec48127_5092_1_6 ec48127_5092_1_281 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a) ec48127_5092_1_6 (ec48127_5092_1_617 B K H a) ec48127_5092_1_281 (ec48127_5092_1_703 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_790 :
    Nat :=
  Nat.add ec48127_5092_1_707 ec48127_5092_1_748

omit g in
theorem ec48127_5092_1_791 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_5092_1_617 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_77 ec48127_5092_1_6) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_704 B K H a ec48127_5092_1_6 (ec48127_5092_1_617 B K H a) ec48127_5092_1_281 (ec48127_5092_1_703 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_794 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_370) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_370 (ec48127_5092_1_348 B K H a) (ec48127_5092_1_786 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_799 :
    Nat :=
  Nat.add ec48127_5092_1_738 ec48127_5092_1_736

omit g in
@[reducible] noncomputable def ec48127_5092_1_801 :
    Nat :=
  Nat.add ec48127_5092_1_742 ec48127_5092_1_743

omit g in
@[reducible] noncomputable def ec48127_5092_1_803 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_385) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_385 (ec48127_5092_1_403 B K) (ec48127_5092_1_794 B K H a)

omit g in
theorem ec48127_5092_1_805 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_77 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_702 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565117898752)) (ec48127_5092_1_789 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_806 :
    Nat :=
  Nat.add ec48127_5092_1_774 ec48127_5092_1_754

omit g in
@[reducible] noncomputable def ec48127_5092_1_807 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_395) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_395 (ec48127_5092_1_262 B K) (ec48127_5092_1_803 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_811 :
    Nat :=
  Nat.add ec48127_5092_1_778 ec48127_5092_1_751

omit g in
@[reducible] noncomputable def ec48127_5092_1_812 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_406) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_406 (ec48127_5092_1_17 K) (ec48127_5092_1_807 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_814 :
    Nat :=
  Nat.add ec48127_5092_1_775 ec48127_5092_1_779

omit g in
@[reducible] noncomputable def ec48127_5092_1_815 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_416) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_416 (ec48127_5092_1_2 B) (ec48127_5092_1_812 B K H a)

omit g in
theorem ec48127_5092_1_819 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) ec48127_5092_1_55 (ec48127_5092_1_721 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_771 B K H a ec48127_5092_1_55 (ec48127_5092_1_617 B K H a) (ec48127_5092_1_721 B K H a) (ec48127_5092_1_770 B K H a)

omit g in
theorem ec48127_5092_1_820 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) ec48127_5092_1_50 (ec48127_5092_1_720 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_763 B K H a ec48127_5092_1_50 (ec48127_5092_1_617 B K H a) (ec48127_5092_1_720 B K H a) (ec48127_5092_1_764 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_821 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) ec48127_5092_1_430) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) ec48127_5092_1_430 (ec48127_5092_1_697 B K H a) (ec48127_5092_1_815 B K H a)

omit g in
theorem ec48127_5092_1_822 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.add (nat_lit 0) ec48127_5092_1_124) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_706 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 (nat_lit 0) ec48127_5092_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_5092_1_705 B K H a)) (ec48127_5092_1_805 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_5092_1_824 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)

omit g in
theorem ec48127_5092_1_825 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_826 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)

omit g in
theorem ec48127_5092_1_827 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)

omit g in
theorem ec48127_5092_1_828 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_438 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)

omit g in
theorem ec48127_5092_1_830 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_836 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_826 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_838 :
    Nat :=
  Nat.add ec48127_5092_1_799 ec48127_5092_1_801

omit g in
@[reducible] noncomputable def ec48127_5092_1_839 :
    Nat :=
  Nat.add ec48127_5092_1_806 ec48127_5092_1_790

omit g in
@[reducible] noncomputable def ec48127_5092_1_841 :
    Nat :=
  Nat.add ec48127_5092_1_811 ec48127_5092_1_814

omit g in
theorem ec48127_5092_1_842 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) ec48127_5092_1_14 ec48127_5092_1_241 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_771 B K H a ec48127_5092_1_14 (ec48127_5092_1_695 B K H a) ec48127_5092_1_241 (ec48127_5092_1_819 B K H a)

omit g in
theorem ec48127_5092_1_843 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) ec48127_5092_1_10 ec48127_5092_1_274 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_763 B K H a ec48127_5092_1_10 (ec48127_5092_1_695 B K H a) ec48127_5092_1_274 (ec48127_5092_1_820 B K H a)

omit g in
theorem ec48127_5092_1_844 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_119 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_766 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565117898760)) (ec48127_5092_1_842 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_845 :
    Nat :=
  Nat.add ec48127_5092_1_838 ec48127_5092_1_839

omit g in
theorem ec48127_5092_1_990 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_119 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_766 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_992 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) ec48127_5092_1_14) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_721 B K H a

omit g in
theorem ec48127_5092_1_994 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_5092_1_617 B K H a) ec48127_5092_1_284) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_617 B K H a) ec48127_5092_1_284) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_657 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_996 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_617 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_997 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_772 B K H a

omit g in
theorem ec48127_5092_1_999 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) ec48127_5092_1_55 (ec48127_5092_1_721 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_819 B K H a

omit g in
theorem ec48127_5092_1_1000 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_836 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_1001 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898752) ec48127_5092_1_6) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_676 B K H a

omit g in
theorem ec48127_5092_1_1002 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_768 B K H a

omit g in
theorem ec48127_5092_1_1003 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) ec48127_5092_1_376 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.add ec48127_5092_1_376 l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_723 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_1004 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_695 B K H a

omit g in
theorem ec48127_5092_1_1005 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) ec48127_5092_1_50 (ec48127_5092_1_720 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_820 B K H a

omit g in
theorem ec48127_5092_1_1006 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_676 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_5092_1_617 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_77 ec48127_5092_1_6) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_791 B K H a

omit g in
theorem ec48127_5092_1_1007 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_119 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_767 B K H a

omit g in
theorem ec48127_5092_1_1008 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) ec48127_5092_1_10 ec48127_5092_1_274 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_843 B K H a

omit g in
theorem ec48127_5092_1_1009 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_119 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_844 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_1010 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_652 B K H a

omit g in
theorem ec48127_5092_1_1011 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.add (nat_lit 0) ec48127_5092_1_124) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_822 B K H a

omit g in
theorem ec48127_5092_1_1012 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_770 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_1013 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_765 B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_1014 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_705 B K H a

omit g in
theorem ec48127_5092_1_1015 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), Not (@LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K)) → @LT.lt.{0} Real Real.instLT (ec48127_5092_1_30 K) (ec48127_5092_1_1004 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48127_5092_1_1004 B K H a) (ec48127_5092_1_30 K) h

omit g in
@[reducible] noncomputable def ec48127_5092_1_1024 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ ec48127_5092_1_75 B K H a x

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_SingleTargetGluing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

theorem ec30303_784_1_241 :
    ∀ (A c : Real) (f : Real → Prop), @Eq.{1} Real (ec30303_784_1_220 A c) (ec30303_784_1_230 A c) → @Eq.{1} Prop (f (ec30303_784_1_220 A c)) (f (ec30303_784_1_230 A c)) :=
  fun (A c : Real) ↦ @ec30303_784_1_10 (ec30303_784_1_220 A c) (ec30303_784_1_230 A c)

end OAI.NumberTheory.EffectiveVojta.Jacobian
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_73 :
    Nat :=
  ec76064_1669_1_60 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_84 :
    Nat :=
  ec76064_1669_1_56 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_117 :
    Nat :=
  ec76064_1669_1_98 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_120 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1669_1_84

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_130 :
    Nat :=
  ec76064_1669_1_60 ec76064_1669_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_146 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_73

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_157 :
    Nat :=
  ec76064_1669_1_153 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_160 :
    Nat :=
  ec76064_1669_1_152 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_161 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1669_1_130

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_174 :
    Nat :=
  ec76064_1669_1_98 ec76064_1669_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_177 :
    Nat :=
  ec76064_1669_1_99 ec76064_1669_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_197 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec76064_1669_1_146

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_201 :
    Nat → Nat :=
  Nat.add ec76064_1669_1_157

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_222 :
    Nat :=
  ec76064_1669_1_99 ec76064_1669_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_232 :
    Nat :=
  ec76064_1669_1_152 ec76064_1669_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_238 :
    Nat :=
  ec76064_1669_1_98 ec76064_1669_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_243 :
    Nat :=
  ec76064_1669_1_152 ec76064_1669_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_251 :
    Nat :=
  ec76064_1669_1_153 ec76064_1669_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_262 :
    Nat :=
  ec76064_1669_1_153 ec76064_1669_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_264 :
    Nat :=
  ec76064_1669_1_152 ec76064_1669_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_292 :
    Nat :=
  Nat.add ec76064_1669_1_120 ec76064_1669_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_323 :
    Nat :=
  Nat.add ec76064_1669_1_238 ec76064_1669_1_177

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_329 :
    Nat :=
  Nat.add ec76064_1669_1_177 ec76064_1669_1_222

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_324

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_336 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_324

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_339 :
    Nat :=
  ec76064_1669_1_201 ec76064_1669_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_341 :
    Nat :=
  ec76064_1669_1_336 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_342 :
    Nat :=
  ec76064_1669_1_334 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_350 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_352 :
    Nat :=
  ec76064_1669_1_201 ec76064_1669_1_264

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_353 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_362 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1669_1_350

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_363 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_353

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_370 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_1669_1_353

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_371 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_372 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_378 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_86

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_379 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_86

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_381 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_1669_1_371

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_382 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_1669_1_372

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_383 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1669_1_371

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_384 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_1669_1_371

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_385 :
    Nat :=
  Nat.add ec76064_1669_1_251 ec76064_1669_1_262

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_389 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 609886)) ec76064_1669_1_363

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_394 :
    Nat :=
  Nat.add ec76064_1669_1_117 ec76064_1669_1_329

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_396 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_398 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_405 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_183

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_411 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_1669_1_398

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_413 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_183

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_417 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_422 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_425 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_427 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_436 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_263

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_444 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_263

omit [Fintype I] in
theorem ec76064_1669_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409

omit [Fintype I] in
theorem ec76064_1669_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409

omit [Fintype I] in
theorem ec76064_1669_1_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409 ec76064_1669_1_33 ec76064_1669_1_409 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_457 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_274

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_458 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_1669_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_460 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_274

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_469 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_294

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_470 :
    Nat :=
  Nat.add ec76064_1669_1_385 ec76064_1669_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_474 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_294

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_479 :
    Nat :=
  ec76064_1669_1_334 ec76064_1669_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_480 :
    Nat :=
  ec76064_1669_1_336 ec76064_1669_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_481 :
    Nat :=
  Nat.mul (nat_lit 4) ec76064_1669_1_469

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_487 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_1669_1_480

omit [Fintype I] in
theorem ec76064_1669_1_500 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L) d t :=
  fun (L : Nat) ↦ ec76064_1669_1_144 (ec76064_1669_1_456 L)

omit [Fintype I] in
theorem ec76064_1669_1_502 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_85 d) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)

omit [Fintype I] in
theorem ec76064_1669_1_504 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_71 d) :=
  fun (L : Nat) ↦ ec76064_1669_1_135 (ec76064_1669_1_456 L)

omit [Fintype I] in
theorem ec76064_1669_1_505 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_71 d) :=
  fun (L : Nat) ↦ ec76064_1669_1_142 (ec76064_1669_1_456 L)

omit [Fintype I] in
theorem ec76064_1669_1_507 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L) ec76064_1669_1_71 (ec76064_1669_1_456 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_136 (ec76064_1669_1_456 L)

omit [Fintype I] in
theorem ec76064_1669_1_508 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) ec76064_1669_1_85 (ec76064_1669_1_464 L) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)

omit [Fintype I] in
theorem ec76064_1669_1_509 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_85 d) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)

omit [Fintype I] in
theorem ec76064_1669_1_511 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) d t :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)

omit [Fintype I] in
theorem ec76064_1669_1_514 :
    ∀ (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_501 L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_501 L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_501 L) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_501 L)

omit [Fintype I] in
theorem ec76064_1669_1_518 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452

omit [Fintype I] in
theorem ec76064_1669_1_522 :
    ∀ (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_501 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1669_1_501 L)

omit [Fintype I] in
theorem ec76064_1669_1_528 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_523 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1669_1_523

omit [Fintype I] in
theorem ec76064_1669_1_532 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_523 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_523 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_523 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1669_1_523

omit [Fintype I] in
theorem ec76064_1669_1_534 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1669_1_523

omit [Fintype I] in
theorem ec76064_1669_1_540 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1669_1_523

omit [Fintype I] in
theorem ec76064_1669_1_545 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477

omit [Fintype I] in
theorem ec76064_1669_1_547 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477

omit [Fintype I] in
theorem ec76064_1669_1_549 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477

omit [Fintype I] in
theorem ec76064_1669_1_551 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 ec76064_1669_1_74 ec76064_1669_1_475 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475

omit [Fintype I] in
theorem ec76064_1669_1_552 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475

omit [Fintype I] in
theorem ec76064_1669_1_553 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475

omit [Fintype I] in
theorem ec76064_1669_1_558 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 ec76064_1669_1_82 ec76064_1669_1_477 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477

omit [Fintype I] in
theorem ec76064_1669_1_559 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475

omit [Fintype I] in
theorem ec76064_1669_1_561 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_544 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_544 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1669_1_544

omit [Fintype I] in
theorem ec76064_1669_1_562 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1669_1_546

omit [Fintype I] in
theorem ec76064_1669_1_563 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_546 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1669_1_546

omit [Fintype I] in
theorem ec76064_1669_1_564 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_544 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_544 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1669_1_544

omit [Fintype I] in
theorem ec76064_1669_1_567 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_544 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_544 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1669_1_544

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_574 :
    Nat :=
  Nat.add ec76064_1669_1_379 ec76064_1669_1_342

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_581 :
    Nat :=
  ec76064_1669_1_5 ec76064_1669_1_574

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_584 :
    Nat :=
  Nat.add ec76064_1669_1_362 ec76064_1669_1_383

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_591 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10322)) ec76064_1669_1_584

omit [Fintype I] in
theorem ec76064_1669_1_596 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_141 d) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_598 :
    Nat :=
  Nat.add ec76064_1669_1_341 ec76064_1669_1_436

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_599 :
    Nat :=
  Nat.add ec76064_1669_1_413 ec76064_1669_1_384

omit [Fintype I] in
theorem ec76064_1669_1_600 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_141 d) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_601 :
    Nat :=
  Nat.add ec76064_1669_1_417 ec76064_1669_1_370

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_602 :
    Nat :=
  Nat.add ec76064_1669_1_382 ec76064_1669_1_411

omit [Fintype I] in
theorem ec76064_1669_1_603 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) d t :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)

omit [Fintype I] in
theorem ec76064_1669_1_604 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) ec76064_1669_1_141 (ec76064_1669_1_571 L) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)

omit [Fintype I] in
theorem ec76064_1669_1_606 :
    ∀ (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_605 L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_605 L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_605 L) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_605 L)

omit [Fintype I] in
theorem ec76064_1669_1_609 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L) ec76064_1669_1_71 (ec76064_1669_1_580 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_136 (ec76064_1669_1_580 L)

omit [Fintype I] in
theorem ec76064_1669_1_612 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_71 d) :=
  fun (L : Nat) ↦ ec76064_1669_1_142 (ec76064_1669_1_580 L)

omit [Fintype I] in
theorem ec76064_1669_1_613 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L) d t :=
  fun (L : Nat) ↦ ec76064_1669_1_144 (ec76064_1669_1_580 L)

omit [Fintype I] in
theorem ec76064_1669_1_614 :
    ∀ (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_71 d) :=
  fun (L : Nat) ↦ ec76064_1669_1_135 (ec76064_1669_1_580 L)

omit [Fintype I] in
theorem ec76064_1669_1_615 :
    ∀ (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_608 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_608 L) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_608 L) (Nat.add k l) Bool.false :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_608 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_616 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1349)) ec76064_1669_1_602

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_617 :
    Nat :=
  ec76064_1669_1_5 ec76064_1669_1_598

omit [Fintype I] in
theorem ec76064_1669_1_618 :
    ∀ (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_608 L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_608 L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_608 L) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_608 L)

omit [Fintype I] in
theorem ec76064_1669_1_619 :
    ∀ (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_608 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1669_1_608 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_624 :
    Nat :=
  Nat.add ec76064_1669_1_352 ec76064_1669_1_470

omit [Fintype I] in
theorem ec76064_1669_1_628 :
    ∀ (L : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_605 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1669_1_52) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_605 L) y l → @LE.le.{0} Real Real.instLE ec76064_1669_1_52 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_605 L) (Nat.add k l) Bool.false :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_605 L) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_630 :
    Nat :=
  Nat.add ec76064_1669_1_457 ec76064_1669_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_633 :
    Nat :=
  Nat.add ec76064_1669_1_405 ec76064_1669_1_436

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_635 :
    Nat :=
  Nat.add ec76064_1669_1_372 ec76064_1669_1_479

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_639 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63999)) ec76064_1669_1_633

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_640 :
    Nat :=
  ec76064_1669_1_5 ec76064_1669_1_635

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_642 :
    Nat :=
  Nat.add ec76064_1669_1_474 ec76064_1669_1_413

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_643 :
    Nat :=
  Nat.add ec76064_1669_1_458 ec76064_1669_1_425

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_644 :
    Nat :=
  Nat.add ec76064_1669_1_487 ec76064_1669_1_396

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_646 :
    Nat :=
  ec76064_1669_1_3 ec76064_1669_1_643

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_669 :
    Nat :=
  Nat.add ec76064_1669_1_389 ec76064_1669_1_591

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_672 :
    Nat :=
  Nat.add ec76064_1669_1_422 ec76064_1669_1_599

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_675 :
    Nat :=
  ec76064_1669_1_10 ec76064_1669_1_672

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_680 :
    Nat :=
  Nat.add ec76064_1669_1_481 ec76064_1669_1_601

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_681 :
    Nat :=
  Nat.add ec76064_1669_1_427 ec76064_1669_1_630

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_682 :
    Nat :=
  Nat.add ec76064_1669_1_644 ec76064_1669_1_378

omit [Fintype I] in
theorem ec76064_1669_1_685 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409 ec76064_1669_1_4 ec76064_1669_1_171 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409 ec76064_1669_1_4 ec76064_1669_1_296 ec76064_1669_1_171 ec76064_1669_1_450

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_687 :
    Nat :=
  ec76064_1669_1_5 ec76064_1669_1_682

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_688 :
    Nat :=
  ec76064_1669_1_3 ec76064_1669_1_681

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_689 :
    Nat :=
  ec76064_1669_1_10 ec76064_1669_1_680

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_695 :
    Nat :=
  Nat.add ec76064_1669_1_460 ec76064_1669_1_642

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_697 :
    Nat :=
  ec76064_1669_1_3 ec76064_1669_1_695

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_708 :
    Nat :=
  Nat.add ec76064_1669_1_616 ec76064_1669_1_617

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_709 :
    Nat :=
  Nat.add ec76064_1669_1_640 ec76064_1669_1_581

omit [Fintype I] in
theorem ec76064_1669_1_710 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L) ec76064_1669_1_43 (ec76064_1669_1_358 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_500 L ec76064_1669_1_43 ec76064_1669_1_109 (ec76064_1669_1_358 L) (ec76064_1669_1_507 L)

omit [Fintype I] in
theorem ec76064_1669_1_711 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) ec76064_1669_1_45 (ec76064_1669_1_360 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_511 L ec76064_1669_1_45 ec76064_1669_1_109 (ec76064_1669_1_360 L) (ec76064_1669_1_508 L)

omit [Fintype I] in
theorem ec76064_1669_1_719 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 ec76064_1669_1_40 ec76064_1669_1_410 :=
  ec76064_1669_1_549 ec76064_1669_1_40 ec76064_1669_1_26 ec76064_1669_1_410 ec76064_1669_1_558

omit [Fintype I] in
theorem ec76064_1669_1_720 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 ec76064_1669_1_36 ec76064_1669_1_412 :=
  ec76064_1669_1_552 ec76064_1669_1_36 ec76064_1669_1_25 ec76064_1669_1_412 ec76064_1669_1_551

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_726 :
    Nat :=
  Nat.add ec76064_1669_1_639 ec76064_1669_1_669

omit [Fintype I] in
theorem ec76064_1669_1_729 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) ec76064_1669_1_79 (ec76064_1669_1_441 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_603 L ec76064_1669_1_79 ec76064_1669_1_109 (ec76064_1669_1_441 L) (ec76064_1669_1_604 L)

omit [Fintype I] in
theorem ec76064_1669_1_733 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L) ec76064_1669_1_43 ec76064_1669_1_419 :=
  fun (L : Nat) ↦ ec76064_1669_1_613 L ec76064_1669_1_43 (ec76064_1669_1_272 L) ec76064_1669_1_419 (ec76064_1669_1_609 L)

omit [Fintype I] in
theorem ec76064_1669_1_736 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_456 L) ec76064_1669_1_20 (ec76064_1669_1_300 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_500 L ec76064_1669_1_20 (ec76064_1669_1_28 L) (ec76064_1669_1_300 L) (ec76064_1669_1_710 L)

omit [Fintype I] in
theorem ec76064_1669_1_737 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) ec76064_1669_1_8 (ec76064_1669_1_293 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_511 L ec76064_1669_1_8 (ec76064_1669_1_28 L) (ec76064_1669_1_293 L) (ec76064_1669_1_711 L)

omit [Fintype I] in
theorem ec76064_1669_1_738 :
    ∀ (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)) (ec76064_1669_1_28 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_85 ec76064_1669_1_8) :=
  fun (L : Nat) ↦ ec76064_1669_1_509 L ec76064_1669_1_8 (ec76064_1669_1_28 L) (ec76064_1669_1_293 L) (ec76064_1669_1_711 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_740 :
    Nat :=
  Nat.add ec76064_1669_1_646 ec76064_1669_1_709

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_744 :
    Nat :=
  Nat.add ec76064_1669_1_675 ec76064_1669_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_745 :
    Nat :=
  Nat.add ec76064_1669_1_688 ec76064_1669_1_689

omit [Fintype I] in
theorem ec76064_1669_1_747 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477 ec76064_1669_1_14 ec76064_1669_1_189 :=
  ec76064_1669_1_549 ec76064_1669_1_14 ec76064_1669_1_296 ec76064_1669_1_189 ec76064_1669_1_719

omit [Fintype I] in
theorem ec76064_1669_1_748 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475 ec76064_1669_1_11 ec76064_1669_1_179 :=
  ec76064_1669_1_552 ec76064_1669_1_11 ec76064_1669_1_296 ec76064_1669_1_179 ec76064_1669_1_720

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_754 :
    Nat :=
  Nat.add ec76064_1669_1_687 ec76064_1669_1_708

omit [Fintype I] in
theorem ec76064_1669_1_760 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) ec76064_1669_1_35 (ec76064_1669_1_377 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_603 L ec76064_1669_1_35 (ec76064_1669_1_28 L) (ec76064_1669_1_377 L) (ec76064_1669_1_729 L)

omit [Fintype I] in
theorem ec76064_1669_1_761 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 (ec76064_1669_1_580 L) ec76064_1669_1_20 ec76064_1669_1_210 :=
  fun (L : Nat) ↦ ec76064_1669_1_613 L ec76064_1669_1_20 ec76064_1669_1_296 ec76064_1669_1_210 (ec76064_1669_1_733 L)

omit [Fintype I] in
theorem ec76064_1669_1_764 :
    ∀ (L : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_324 d) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)

omit [Fintype I] in
theorem ec76064_1669_1_765 :
    ∀ (L : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) d t :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)

omit [Fintype I] in
theorem ec76064_1669_1_766 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_324 (ec76064_1669_1_762 L B) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)

omit [Fintype I] in
theorem ec76064_1669_1_768 :
    ∀ (L : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_324 d) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)

omit [Fintype I] in
theorem ec76064_1669_1_769 :
    ∀ (L : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_770 :
    ∀ (L : Nat) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_771 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_772 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add k l) Bool.true :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_773 :
    ∀ (L : Nat) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ n) k) s :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_774 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_775 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_776 :
    ∀ (L : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1669_1_767 L B)

omit [Fintype I] in
theorem ec76064_1669_1_783 :
    ∀ (L : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) ec76064_1669_1_296 ec76064_1669_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1669_1_296) (Nat.mul n ec76064_1669_1_371) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_776 L B ec76064_1669_1_296 ec76064_1669_1_371

omit [Fintype I] in
theorem ec76064_1669_1_784 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L) ec76064_1669_1_19 ec76064_1669_1_178 :=
  fun (L : Nat) ↦ ec76064_1669_1_603 L ec76064_1669_1_19 (ec76064_1669_1_258 L) ec76064_1669_1_178 (ec76064_1669_1_760 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_785 :
    Nat :=
  Nat.add ec76064_1669_1_726 ec76064_1669_1_740

omit [Fintype I] in
theorem ec76064_1669_1_789 :
    ∀ (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1669_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_141 (nat_lit 1)) :=
  fun (L : Nat) ↦ ec76064_1669_1_600 L (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec76064_1669_1_784 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_790 :
    Nat :=
  Nat.add ec76064_1669_1_744 ec76064_1669_1_745

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_798 :
    Nat :=
  Nat.add ec76064_1669_1_754 ec76064_1669_1_790

omit [Fintype I] in
theorem ec76064_1669_1_805 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_314 (ec76064_1669_1_757 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_314 ec76064_1669_1_25 (ec76064_1669_1_757 L B) (ec76064_1669_1_766 L B)

omit [Fintype I] in
theorem ec76064_1669_1_814 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_819 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_826 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_294 (ec76064_1669_1_749 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_294 (ec76064_1669_1_288 L) (ec76064_1669_1_749 L B) (ec76064_1669_1_805 L B)

omit [Fintype I] in
theorem ec76064_1669_1_827 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_274 (ec76064_1669_1_732 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_274 (ec76064_1669_1_364 L) (ec76064_1669_1_732 L B) (ec76064_1669_1_826 L B)

omit [Fintype I] in
theorem ec76064_1669_1_828 :
    ∀ (L : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_258 L) :=
  fun (L : Nat) ↦ ec76064_1669_1_143 (ec76064_1669_1_456 L) (ec76064_1669_1_241 ec76064_1669_1_485) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_258 L) (nat_lit 0) ec76064_1669_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_1669_1_501 L)) (ec76064_1669_1_505 L (nat_lit 1) (ec76064_1669_1_258 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_1669_1_736 L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1669_1_514 L ec76064_1669_1_237 ec76064_1669_1_485 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_501 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_28 L) (nat_lit 0) ec76064_1669_1_170 (ec76064_1669_1_522 L) (ec76064_1669_1_504 L ec76064_1669_1_20 (ec76064_1669_1_28 L) (ec76064_1669_1_300 L) (ec76064_1669_1_710 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules L).1) (ec76064_1669_1_514 L ec76064_1669_1_248 ec76064_1669_1_399 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1669_1_501 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_109 (nat_lit 0) ec76064_1669_1_235 (ec76064_1669_1_522 L) (ec76064_1669_1_504 L ec76064_1669_1_43 ec76064_1669_1_109 (ec76064_1669_1_358 L) (ec76064_1669_1_507 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 ec76064_1669_1_109 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec76064_1669_1_421)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1669_1_501 L) (ec76064_1669_1_216 L) (ec76064_1669_1_258 L) ec76064_1669_1_321 ec76064_1669_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_1669_1_501 L) (ec76064_1669_1_28 L) ec76064_1669_1_109 ec76064_1669_1_163 ec76064_1669_1_208 (ec76064_1669_1_505 L ec76064_1669_1_20 (ec76064_1669_1_28 L) (ec76064_1669_1_300 L) (ec76064_1669_1_710 L)) (ec76064_1669_1_505 L ec76064_1669_1_43 ec76064_1669_1_109 (ec76064_1669_1_358 L) (ec76064_1669_1_507 L))) (ec76064_1669_1_504 L (nat_lit 1) (ec76064_1669_1_258 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_1669_1_736 L)) (ec76064_1669_1_69 L))))

omit [Fintype I] in
theorem ec76064_1669_1_829 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_263 (ec76064_1669_1_725 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_263 (ec76064_1669_1_15 B) (ec76064_1669_1_725 L B) (ec76064_1669_1_827 L B)

omit [Fintype I] in
theorem ec76064_1669_1_830 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) (ec76064_1669_1_15 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_324 ec76064_1669_1_263) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_768 L B ec76064_1669_1_263 (ec76064_1669_1_15 B) (ec76064_1669_1_725 L B) (ec76064_1669_1_827 L B)

omit [Fintype I] in
theorem ec76064_1669_1_832 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_242 (ec76064_1669_1_707 L) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_242 (ec76064_1669_1_289 B) (ec76064_1669_1_707 L) (ec76064_1669_1_829 L B)

omit [Fintype I] in
theorem ec76064_1669_1_833 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_218 (ec76064_1669_1_673 L) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_218 (ec76064_1669_1_272 L) (ec76064_1669_1_673 L) (ec76064_1669_1_832 L B)

omit [Fintype I] in
theorem ec76064_1669_1_834 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_183 ec76064_1669_1_659 :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_183 (ec76064_1669_1_58 L) ec76064_1669_1_659 (ec76064_1669_1_833 L B)

omit [Fintype I] in
theorem ec76064_1669_1_835 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) (ec76064_1669_1_58 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_324 ec76064_1669_1_183) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_768 L B ec76064_1669_1_183 (ec76064_1669_1_58 L) ec76064_1669_1_659 (ec76064_1669_1_833 L B)

omit [Fintype I] in
theorem ec76064_1669_1_836 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_139 ec76064_1669_1_627 :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_139 ec76064_1669_1_26 ec76064_1669_1_627 (ec76064_1669_1_834 L B)

omit [Fintype I] in
theorem ec76064_1669_1_839 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_86 ec76064_1669_1_583 :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_86 ec76064_1669_1_29 ec76064_1669_1_583 (ec76064_1669_1_836 L B)

omit [Fintype I] in
theorem ec76064_1669_1_840 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) ec76064_1669_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_324 ec76064_1669_1_34) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_768 L B ec76064_1669_1_34 ec76064_1669_1_296 ec76064_1669_1_406 (ec76064_1669_1_839 L B)

omit [Fintype I] in
theorem ec76064_1669_1_841 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_34 ec76064_1669_1_406 :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_34 ec76064_1669_1_296 ec76064_1669_1_406 (ec76064_1669_1_839 L B)

omit [Fintype I] in
theorem ec76064_1669_1_842 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1669_1_296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_324 ec76064_1669_1_34) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_764 L B ec76064_1669_1_34 ec76064_1669_1_296 ec76064_1669_1_406 (ec76064_1669_1_839 L B)

omit [Fintype I] in
theorem ec76064_1669_1_843 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) ec76064_1669_1_2 ec76064_1669_1_335 :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_765 L B ec76064_1669_1_2 ec76064_1669_1_52 ec76064_1669_1_335 (ec76064_1669_1_841 L B)

omit [Fintype I] in
theorem ec76064_1669_1_844 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) ec76064_1669_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_324 ec76064_1669_1_2) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_768 L B ec76064_1669_1_2 ec76064_1669_1_52 ec76064_1669_1_335 (ec76064_1669_1_841 L B)

omit [Fintype I] in
theorem ec76064_1669_1_849 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_272 L) ec76064_1669_1_94) (Nat.add ec76064_1669_1_417 ec76064_1669_1_370) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_771 L B (ec76064_1669_1_272 L) ec76064_1669_1_94 ec76064_1669_1_417 ec76064_1669_1_370 (ec76064_1669_1_768 L B ec76064_1669_1_218 (ec76064_1669_1_272 L) (ec76064_1669_1_673 L) (ec76064_1669_1_832 L B)) (ec76064_1669_1_776 L B ec76064_1669_1_52 ec76064_1669_1_353 (nat_lit 8) (ec76064_1669_1_844 L B))

omit [Fintype I] in
theorem ec76064_1669_1_851 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_767 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_58 L) ec76064_1669_1_312) (Nat.add ec76064_1669_1_413 ec76064_1669_1_384) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_771 L B (ec76064_1669_1_58 L) ec76064_1669_1_312 ec76064_1669_1_413 ec76064_1669_1_384 (ec76064_1669_1_835 L B) (ec76064_1669_1_783 L B (nat_lit 1) (ec76064_1669_1_840 L B))

omit [Fintype I] in
theorem ec76064_1669_1_857 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE ec76064_1669_1_304 ec76064_1669_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_382 ec76064_1669_1_411) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_775 L B ec76064_1669_1_304 ec76064_1669_1_55 ec76064_1669_1_382 ec76064_1669_1_411 (ec76064_1669_1_769 L B ec76064_1669_1_296 ec76064_1669_1_372 (nat_lit 594) (ec76064_1669_1_842 L B)) (ec76064_1669_1_776 L B ec76064_1669_1_26 ec76064_1669_1_398 (nat_lit 256) (ec76064_1669_1_768 L B ec76064_1669_1_139 ec76064_1669_1_26 ec76064_1669_1_627 (ec76064_1669_1_834 L B)))

omit [Fintype I] in
theorem ec76064_1669_1_859 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_382 ec76064_1669_1_411) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_857 L B ec76064_1669_1_205

omit [Fintype I] in
theorem ec76064_1669_1_860 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real ec76064_1669_1_291 ec76064_1669_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_379 ec76064_1669_1_342) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_774 L B ec76064_1669_1_29 ec76064_1669_1_291 ec76064_1669_1_379 ec76064_1669_1_342 (ec76064_1669_1_764 L B ec76064_1669_1_86 ec76064_1669_1_29 ec76064_1669_1_583 (ec76064_1669_1_836 L B)) (ec76064_1669_1_768 L B (nat_lit 1) ec76064_1669_1_291 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15528748)) (ec76064_1669_1_843 L B))

omit [Fintype I] in
theorem ec76064_1669_1_861 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_379 ec76064_1669_1_342) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_860 L B ec76064_1669_1_337

omit [Fintype I] in
theorem ec76064_1669_1_862 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ (nat_lit 1349)) ec76064_1669_1_602) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_773 L B ec76064_1669_1_602 Bool.false (nat_lit 1349) (ec76064_1669_1_859 L B)

omit [Fintype I] in
theorem ec76064_1669_1_864 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real ec76064_1669_1_29 ec76064_1669_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_644 ec76064_1669_1_378) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_774 L B ec76064_1669_1_186 ec76064_1669_1_29 ec76064_1669_1_644 ec76064_1669_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_1669_1_767 L B) ec76064_1669_1_53 ec76064_1669_1_26 ec76064_1669_1_487 ec76064_1669_1_396 (ec76064_1669_1_769 L B ec76064_1669_1_25 ec76064_1669_1_480 (nat_lit 1) (ec76064_1669_1_764 L B ec76064_1669_1_314 ec76064_1669_1_25 (ec76064_1669_1_757 L B) (ec76064_1669_1_766 L B))) (ec76064_1669_1_764 L B ec76064_1669_1_139 ec76064_1669_1_26 ec76064_1669_1_627 (ec76064_1669_1_834 L B))) (ec76064_1669_1_768 L B ec76064_1669_1_86 ec76064_1669_1_29 ec76064_1669_1_583 (ec76064_1669_1_836 L B))

omit [Fintype I] in
theorem ec76064_1669_1_865 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_644 ec76064_1669_1_378) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_864 L B ec76064_1669_1_203

omit [Fintype I] in
theorem ec76064_1669_1_866 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ (nat_lit 345599)) ec76064_1669_1_574) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_773 L B ec76064_1669_1_574 Bool.false (nat_lit 345599) (ec76064_1669_1_861 L B)

omit [Fintype I] in
theorem ec76064_1669_1_868 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) ec76064_1669_1_617 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_616 ec76064_1669_1_617) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_770 L B ec76064_1669_1_616 ec76064_1669_1_617 Bool.false Bool.false (ec76064_1669_1_862 L B)

omit [Fintype I] in
theorem ec76064_1669_1_870 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT (ec76064_1669_1_289 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_364 L) ec76064_1669_1_307) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_427 ec76064_1669_1_630) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_772 L B (ec76064_1669_1_289 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_364 L) ec76064_1669_1_307) ec76064_1669_1_427 ec76064_1669_1_630 (ec76064_1669_1_764 L B ec76064_1669_1_242 (ec76064_1669_1_289 B) (ec76064_1669_1_707 L) (ec76064_1669_1_829 L B)) (ec76064_1669_1_771 L B (ec76064_1669_1_364 L) ec76064_1669_1_307 ec76064_1669_1_457 ec76064_1669_1_381 (ec76064_1669_1_768 L B ec76064_1669_1_274 (ec76064_1669_1_364 L) (ec76064_1669_1_732 L B) (ec76064_1669_1_826 L B)) (ec76064_1669_1_783 L B (nat_lit 2) (ec76064_1669_1_840 L B)))

omit [Fintype I] in
theorem ec76064_1669_1_874 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ (nat_lit 345599)) ec76064_1669_1_682) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_773 L B ec76064_1669_1_682 Bool.false (nat_lit 345599) (ec76064_1669_1_865 L B)

omit [Fintype I] in
theorem ec76064_1669_1_875 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT ec76064_1669_1_95 ec76064_1669_1_313 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_362 ec76064_1669_1_383) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_772 L B ec76064_1669_1_95 ec76064_1669_1_313 ec76064_1669_1_362 ec76064_1669_1_383 (ec76064_1669_1_769 L B ec76064_1669_1_52 ec76064_1669_1_350 (nat_lit 69) (ec76064_1669_1_764 L B ec76064_1669_1_2 ec76064_1669_1_52 ec76064_1669_1_335 (ec76064_1669_1_841 L B))) (ec76064_1669_1_783 L B (nat_lit 100) (ec76064_1669_1_840 L B))

omit [Fintype I] in
theorem ec76064_1669_1_876 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_362 ec76064_1669_1_383) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_875 L B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit [Fintype I] in
theorem ec76064_1669_1_877 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ (nat_lit 10322)) ec76064_1669_1_584) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_773 L B ec76064_1669_1_584 Bool.true (nat_lit 10322) (ec76064_1669_1_876 L B)

omit [Fintype I] in
theorem ec76064_1669_1_878 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_288 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_272 L) ec76064_1669_1_94) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_481 ec76064_1669_1_601) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_772 L B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_288 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_272 L) ec76064_1669_1_94) ec76064_1669_1_481 ec76064_1669_1_601 (ec76064_1669_1_769 L B (ec76064_1669_1_288 L) ec76064_1669_1_469 (nat_lit 4) (ec76064_1669_1_764 L B ec76064_1669_1_294 (ec76064_1669_1_288 L) (ec76064_1669_1_749 L B) (ec76064_1669_1_805 L B))) (ec76064_1669_1_849 L B)

omit [Fintype I] in
theorem ec76064_1669_1_879 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) ec76064_1669_1_708 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_687 ec76064_1669_1_708) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_770 L B ec76064_1669_1_687 ec76064_1669_1_708 Bool.false Bool.false (ec76064_1669_1_874 L B)

omit [Fintype I] in
theorem ec76064_1669_1_888 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (ec76064_1669_1_272 L) (ec76064_1669_1_361 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_422 ec76064_1669_1_599) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_775 L B (ec76064_1669_1_272 L) (ec76064_1669_1_361 L) ec76064_1669_1_422 ec76064_1669_1_599 (ec76064_1669_1_764 L B ec76064_1669_1_218 (ec76064_1669_1_272 L) (ec76064_1669_1_673 L) (ec76064_1669_1_832 L B)) (ec76064_1669_1_851 L B)

omit [Fintype I] in
theorem ec76064_1669_1_890 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_481 ec76064_1669_1_601) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_878 L B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_growth Bool.false (ec76064_1669_1_272 L)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_108 (ec76064_1669_1_272 L) ec76064_1669_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec76064_1669_1_52 (ec76064_1669_1_258 L) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec76064_1669_1_226 L)).2 (ec76064_1669_1_828 L)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

omit [Fintype I] in
theorem ec76064_1669_1_899 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ (nat_lit 12799)) ec76064_1669_1_680) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_773 L B ec76064_1669_1_680 Bool.true (nat_lit 12799) (ec76064_1669_1_890 L B)

omit [Fintype I] in
theorem ec76064_1669_1_918 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_640 ec76064_1669_1_581) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_770 L B ec76064_1669_1_640 ec76064_1669_1_581 Bool.false Bool.false (ec76064_1669_1_773 L B ec76064_1669_1_635 Bool.false (nat_lit 345599) (ec76064_1669_1_774 L B ec76064_1669_1_296 ec76064_1669_1_25 ec76064_1669_1_372 ec76064_1669_1_479 (ec76064_1669_1_842 L B) (ec76064_1669_1_768 L B ec76064_1669_1_314 ec76064_1669_1_25 (ec76064_1669_1_757 L B) (ec76064_1669_1_766 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec76064_1669_1_866 L B)

omit [Fintype I] in
theorem ec76064_1669_1_919 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_389 ec76064_1669_1_591) (Bool.or Bool.true Bool.true) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_770 L B ec76064_1669_1_389 ec76064_1669_1_591 Bool.true Bool.true (ec76064_1669_1_773 L B ec76064_1669_1_363 Bool.true (nat_lit 609886) (ec76064_1669_1_772 L B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 (nat_lit 0) ec76064_1669_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1669_1_767 L B)) (ec76064_1669_1_844 L B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec76064_1669_1_877 L B)

omit [Fintype I] in
theorem ec76064_1669_1_967 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_646 ec76064_1669_1_709) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_770 L B ec76064_1669_1_646 ec76064_1669_1_709 Bool.false Bool.false (ec76064_1669_1_773 L B ec76064_1669_1_643 Bool.false (nat_lit 51199) (ec76064_1669_1_774 L B (ec76064_1669_1_49 B) (ec76064_1669_1_289 B) ec76064_1669_1_458 ec76064_1669_1_425 (ec76064_1669_1_769 L B (ec76064_1669_1_15 B) ec76064_1669_1_444 (nat_lit 8) (ec76064_1669_1_764 L B ec76064_1669_1_263 (ec76064_1669_1_15 B) (ec76064_1669_1_725 L B) (ec76064_1669_1_827 L B))) (ec76064_1669_1_768 L B ec76064_1669_1_242 (ec76064_1669_1_289 B) (ec76064_1669_1_707 L) (ec76064_1669_1_829 L B)) (ec76064_1669_1_204 B))) (ec76064_1669_1_918 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1048 :
    ∀ (L : Nat) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ n) k) s :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_773 L B

omit [Fintype I] in
theorem ec76064_1669_1_1051 :
    ∀ (L : Nat) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_770 L B

omit [Fintype I] in
theorem ec76064_1669_1_1052 :
    ∀ (L : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_324 d) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_764 L B

omit [Fintype I] in
theorem ec76064_1669_1_1058 :
    ∀ (L : Nat) (B : Real), Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec76064_1669_1_258 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec76064_1669_1_28 L)) :=
  fun (L : Nat) (B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B))) ↦ ec76064_1669_1_38 (nat_lit 1) (ec76064_1669_1_258 L) (ec76064_1669_1_28 L) (ec76064_1669_1_828 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L) (Nat.add ec76064_1669_1_394 ec76064_1669_1_323) (ec76064_1669_1_258 L) (ec76064_1669_1_59 L) (ec76064_1669_1_99 (nat_lit 1)) (Nat.mul (nat_lit 2) ec76064_1669_1_174) (ec76064_1669_1_509 L (nat_lit 1) (ec76064_1669_1_258 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec76064_1669_1_737 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1669_1_503 L) (ec76064_1669_1_28 L) ec76064_1669_1_174 (nat_lit 2) (ec76064_1669_1_502 L ec76064_1669_1_8 (ec76064_1669_1_28 L) (ec76064_1669_1_293 L) (ec76064_1669_1_711 L))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_503 L) ec76064_1669_1_394 ec76064_1669_1_323 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1669_1_503 L) (ec76064_1669_1_258 L) (ec76064_1669_1_216 L) ec76064_1669_1_117 ec76064_1669_1_329 (ec76064_1669_1_502 L (nat_lit 1) (ec76064_1669_1_258 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec76064_1669_1_737 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1669_1_503 L) (ec76064_1669_1_28 L) ec76064_1669_1_109 ec76064_1669_1_177 ec76064_1669_1_222 (ec76064_1669_1_738 L) (ec76064_1669_1_509 L ec76064_1669_1_45 ec76064_1669_1_109 (ec76064_1669_1_360 L) (ec76064_1669_1_508 L))) (ec76064_1669_1_69 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1669_1_503 L) ec76064_1669_1_109 (ec76064_1669_1_28 L) ec76064_1669_1_238 ec76064_1669_1_177 (ec76064_1669_1_502 L ec76064_1669_1_45 ec76064_1669_1_109 (ec76064_1669_1_360 L) (ec76064_1669_1_508 L)) (ec76064_1669_1_738 L) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec76064_1669_1_109 ec76064_1669_1_52 (ec76064_1669_1_28 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76064_1669_1_109 ec76064_1669_1_52 ec76064_1669_1_317) (ec76064_1669_1_1056 L B h)))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_714 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_93 R ec76064_2162_1_669

omit [Fintype I] in
theorem ec76064_2162_1_844 :
    ∀ (y : Real), @LT.lt.{0} Real Real.instLT ec76064_2162_1_819 y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec76064_2162_1_819 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_819) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true ec76064_2162_1_819

omit [Fintype I] in
theorem ec76064_2162_1_1178 :
    @LE.le.{0} Real Real.instLE ec76064_2162_1_634 ec76064_2162_1_150 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76064_2162_1_634 ec76064_2162_1_150 ec76064_2162_1_783

omit [Fintype I] in
theorem ec76064_2162_1_1360 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_634 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 ec76064_2162_1_634 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec76064_2162_1_1184

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1461 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1340 K b R ec76064_2162_1_802

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1559 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_750 (ec76064_2162_1_1461 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1651 :
    ∀ (K b : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_2162_1_1256 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec76064_2162_1_932 K b))) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_2162_1_1256 K b) (ec76064_2162_1_932 K b) Bool.false (nat_lit 2) (nat_lit 0) (ec76064_2162_1_1253 K b)

omit [Fintype I] in
theorem ec76064_2162_1_2005 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_1501 K b R M) (ec76064_2162_1_1458 K b R M) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec76064_2162_1_1370 K b R M) (ec76064_2162_1_803 K) (ec76064_2162_1_631 K) (ec76064_2162_1_1501 K b R M) (ec76064_2162_1_1458 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_2162_1_1393 K b R M (ec76064_2162_1_803 K)) (ec76064_2162_1_1501 K b R M) (ec76064_2162_1_1544 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_2162_1_1370 K b R M) (ec76064_2162_1_803 K) (ec76064_2162_1_1409 K b R M) (ec76064_2162_1_988 K) (ec76064_2162_1_1544 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R) (ec76064_2162_1_727 M) (ec76064_2162_1_1333 K b R) (ec76064_2162_1_1409 K b R M) (ec76064_2162_1_535 M) (ec76064_2162_1_1263 K b R) (ec76064_2162_1_534 M ec76064_2162_1_150 (ec76064_2162_1_1333 K b R) (ec76064_2162_1_1333 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec76064_2162_1_1333 K b R)))) (ec76064_2162_1_816 K) (ec76064_2162_1_534 M (ec76064_2162_1_1333 K b R) (ec76064_2162_1_988 K) (ec76064_2162_1_1472 K b R) (ec76064_2162_1_1687 K b R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M) (ec76064_2162_1_1472 K b R) (ec76064_2162_1_727 M) (ec76064_2162_1_1544 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_2162_1_1255 K b R) (ec76064_2162_1_803 K) (ec76064_2162_1_1333 K b R) (ec76064_2162_1_988 K) (ec76064_2162_1_1472 K b R) (ec76064_2162_1_1263 K b R) (ec76064_2162_1_816 K) (ec76064_2162_1_1687 K b R)) (ec76064_2162_1_535 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec76064_2162_1_490 M) (ec76064_2162_1_1472 K b R) ec76064_2162_1_150 (ec76064_2162_1_1472 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec76064_2162_1_1472 K b R))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_2162_1_1458 K b R M)) (ec76064_2162_1_1361 K)

omit [Fintype I] in
theorem ec76064_2162_1_2633 :
    ∀ (K b : Real), And (@LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_795 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_795 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_795 K) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_795 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true b) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_795 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true b) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_795 K)))))))) :=
  fun (K b : Real) ↦ ec76064_2162_1_872 K b

omit [Fintype I] in
theorem ec76064_2162_1_2645 :
    ∀ (K b : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → Not (ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2636 K b) :=
  fun (K b : Real) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (h : Not (ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2635 K b) (ec76064_2162_1_2636 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_800 K) (ec76064_2162_1_2635 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_629 K) (ec76064_2162_1_800 K) ((ec76064_2162_1_619 K).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules K ec76064_2162_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (ec76064_2162_1_1548 K)) (ec76064_2162_1_2644 K b h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_2162_1_2635 K b) (ec76064_2162_1_2636 K b) ((ec76064_2162_1_930 K b).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2639 K b) (ec76064_2162_1_2636 K b) ((ec76064_2162_1_1 b (ec76064_2162_1_631 K)).2.2.2.2.1 hb (ec76064_2162_1_779 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec76064_2162_1_2636 K b) (ec76064_2162_1_2639 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist b (ec76064_2162_1_803 K) (ec76064_2162_1_631 K) (ec76064_2162_1_2636 K b) (ec76064_2162_1_2639 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_2162_1_214 b (ec76064_2162_1_803 K)) (ec76064_2162_1_2636 K b) (ec76064_2162_1_1090 K b) (ec76064_2162_1_2641 K b) (ec76064_2162_1_2641 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_2162_1_2639 K b)) (ec76064_2162_1_1361 K))))))

omit [Fintype I] in
theorem ec76064_2162_1_2698 :
    ∀ (K b : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_2162_1_1256 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec76064_2162_1_932 K b))) :=
  fun (K b : Real) ↦ ec76064_2162_1_1651 K b

omit [Fintype I] in
theorem ec76064_2162_1_2714 :
    ∀ (K b R : Real), Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT ec76064_2162_1_802 (ec76064_2162_1_2706 K b R) :=
  fun (K b R : Real) (h : Not (ec76064_2162_1_30 (ec76064_2162_1_1312 K b R) ec76064_2162_1_802)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_2162_1_2706 K b R) ec76064_2162_1_802 h

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2732 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1559 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2736 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1461 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2792 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_1501 K b R M) (ec76064_2162_1_1458 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2005 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2796 :
    ∀ (K b R M : Real), Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT ec76064_2162_1_802 (ec76064_2162_1_2769 K b R M) :=
  fun (K b R M : Real) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_2162_1_2769 K b R M) ec76064_2162_1_802 h

omit [Fintype I] in
theorem ec76064_2162_1_2808 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_1501 K b R M) (ec76064_2162_1_1458 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2792 K b R M

omit [Fintype I] in
theorem ec76064_4235_1_153 :
    ∀ (K y : Real), @LT.lt.{0} Real Real.instLT (ec76064_4235_1_141 K) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_141 K) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_141 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec76064_4235_1_141 K)

omit [Fintype I] in
theorem ec76064_4235_1_288 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_4235_1_141 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec76064_4235_1_42 K))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_4235_1_141 K) (ec76064_4235_1_42 K) Bool.false (nat_lit 1) (nat_lit 0) (ec76064_4235_1_80 (ec76064_4235_1_42 K) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] in
theorem ec76064_4235_1_297 :
    ∀ (L : Nat) (K : Real), And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_246 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_246 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_246 K) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_246 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_246 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_246 K)))))))) :=
  fun (L : Nat) (K : Real) ↦ (ec76064_4235_1_67 L (ec76064_4235_1_246 K)).2.2.2.2.2.2

omit [Fintype I] in
theorem ec76064_4235_1_349 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_141 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_42 K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec76064_4235_1_141 K) (ec76064_4235_1_42 K) (ec76064_4235_1_288 K)

omit [Fintype I] in
theorem ec76064_4235_1_694 :
    ∀ (L : Nat) (K : Real), And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_246 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_246 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_246 K) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_246 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_246 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) (ec76064_4235_1_246 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_246 K)))))))) :=
  fun (L : Nat) (K : Real) ↦ ec76064_4235_1_297 L K

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_RationalChart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart certificate from transitions and concentration

Here we obtain `RationalCertificate` by feeding the transition paths into
`LongJets`. In particular we have to descend from positive-slot polynomials with
coefficient fractions (the output of the concentration theorem) to full slot polynomials
with the requisite weighted degrees. This is straightforward after clearing denominators,
which only charges the base degrees.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Transition

variable {I : Type} [Fintype I] {m p : ℕ}

variable [Fact p.Prime] {R : Type} [Field R] [Algebra (ZMod p) R]
  {G : Finset R} {D ε : ℝ}

lemma certificate [DecidableEq I] {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a i, (equations Z (N a) i).totalDegree ≤ b)
    (d D : ℕ) (δ : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ δ) (hε₂ : d * ε ≤ δ)
    (hε₃ : ((d : ℝ) + Fintype.card I) * ε ≤ 1)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (hu : Function.Injective u)
    (l : A → ℕ) (hclear : Clears u G d)
    (hcharts : ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a))
    (L : ℕ) (hL : G.card ≤ L) (hA : Fintype.card A ≤ L) (hl : ∀ a, l a + 1 ≤ L)
    (hi : ImplicitWittTransition) (hc : AtScale I m p D L (moveCost b) ε) :
    HasChartPoly Z N δ m D p := by
  have : CharP R p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) R) p (Fact.out (p := p.Prime)).ne_zero
  choose ls len moves hzu y hy twist using fun a =>
    Transition.path Z (N a) hi u G b hb (hd a) (l a) (hcharts a) m D
  obtain ⟨f, hf, htyp, charts⟩ := hc _ G hL hA ls (fun a => (len a).trans (hl a)) moves
  obtain ⟨q, hq, clear⟩ := hclear (ε * D) (by positivity)
  obtain ⟨F, _, evalF, degF⟩ := present u d q clear f htyp id id
    (symbolic u m) (symbolic_base u)
  have hx : positive (symbolic u m ∘ id) = X :=
    funext fun ⟨i, n⟩ => symbolic_slot u i n
  rw [hx, aeval_X_left_apply] at evalF
  refine ⟨F, ?_, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at evalF
    exact (mul_ne_zero (C_ne_zero.mpr hq) hf) evalF.symm
  · have hw : wt p = scaledWt p (fun _ : I => 1) (s := m+1) := by
      funext; simp [scaledWt]
    rw [hw]
    apply (degF _ (fun _ => zero_le_one) 1 zero_le_one (fun _ => le_rfl)).mono
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hε₃ (Nat.cast_nonneg (α := ℝ) D)]
  intro a
  obtain ⟨g, hg, hgf⟩ := charts a
  obtain ⟨F', varsF', evalF', degF'⟩ := present u d q clear g hg Sum.inl Sum.inr
    (Sum.elim (symbolic u m) (y a)) (symbolic_base u)
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · intro i j h
    simpa using varsF' _ h
  · refine (degF' _ ?_ 1 zero_le_one (fun _ => le_rfl)).mono ?_
    · rintro (_|_)
      · exact zero_le_one
      · exact le_rfl
    · simpa [← mul_assoc] using
        (mul_le_mul_of_nonneg_right hε₂ (Nat.cast_nonneg (α := ℝ) D))
  · intro i
    refine (degF' _ ?_ 0 le_rfl ?_).mono ?_
    · intro; split <;> norm_num
    · simp
    · simpa using (mul_le_mul_of_nonneg_right (add_le_add_right hε₁ 1)
        (Nat.cast_nonneg (α := ℝ) D))
  · intro S _ _ _ xs ys hxs hys
    refine sub_eq_zero.mp (diff_universal Z (N a) u D F F' (hy a) hu (hzu a)
      (show OnGraph Z (N a) xs ys from ⟨hxs, hys⟩) ?_)
    rw [Transition.diff, symbolic_base_eval, symbolic_base_eval, evalF, evalF']
    have : Sum.elim (symbolic u m) (y a) ∘ Sum.inr = y a := rfl
    rw [this, mul_left_comm _ (C q), twist a g, hgf,
      mul_left_comm (C q), sub_self]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end


