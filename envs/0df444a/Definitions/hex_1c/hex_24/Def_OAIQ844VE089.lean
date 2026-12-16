-- Prove2me | Definitions.hex_1c.hex_24.Def_OAIQ844VE089
-- name    : OAIQ844VE089
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:23:42.612956+00:00
-- url     : https://prove2.me/theorems/1c24c3aa-c822-51ab-b8ca-6ccf9258e112
-- title:
--   Definitions bundle OAIQ844VE089 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 440 declarations of OpenAI's Lean: 287 definitions and 153 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_396`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_402`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_409`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_410`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_413`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_499`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_501`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_194` and 247 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_ChartComplexity`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartComplexity.lean), [`EffectiveVojta_Jacobian_GluingSeed`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingSeed.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE056`, `OAIQ844VE058`, `OAIQ844VE059` and `OAIQ844VE060` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE112`, `OAIQ844VE113`, `OAIQ844VE114`, `OAIQ844VE115` and `OAIQ844VE116`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_94.hex_52.Def_OAIQ844VE059
import Definitions.hex_a6.hex_c5.Def_OAIQ844VE060

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-! ## Bounded generators -/

variable {c c' : ℕ} {b : ℝ}

variable [Fintype I] [DecidableEq I]

/-! ## Degree growth under elementary row operations -/

/-! ## Putting the charts together -/

variable {n : ℕ}

open Filter

/-- Uniform chart data for the positive-slot concentration argument. -/
theorem exists_common_chart_generators {A : Type} [Fintype A]
    (hi : Fintype.card I ≤ n) (ha : Fintype.card A ≤ n)
    {Z : MvPolynomial I ℤ} {N : A → I → MvPolynomial I ℤ}
    (dz : Z.totalDegree ≤ n) (dn : ∀ a i, (N a i).totalDegree ≤ n)
    (hz : Z ≠ 0) (hj : ∀ a, clearedJacobian Z (N a) ≠ 0) (hb : 1 ≤ b) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
      (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
        ∃ G : Finset R, G.card ≤ generatorBound n ∧ Clears u G (generatorBound n * fractionDegreeBound n) ∧
          ∀ a, ∃ m, m + 1 ≤ generatorBound n ∧
            GoodChart Z (N a) (ZMod p) (integral u) G b m := by
  filter_upwards [survives _ hz, eventually_all.mpr (fun a => survives _ (hj a))]
    with p hp hj'
  intro _ R _ _ v hv
  have hz' : integral v Z ≠ 0 := (map_ne_zero_iff _ hv).mpr hp
  have h := HasBoundedGenerators.family (fun a =>
    hasBoundedGenerators_of_chart hi dz (dn a) hz' ((map_ne_zero_iff _ hv).mpr (hj' a)) hb)
  refine (h.relax le_rfl ?_).exists_clearing
  calc
    _ ≤ (n + 1) * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_right _ (ha.trans (Nat.le_succ _))
    _ = _ := by unfold generatorBound; ring

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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
@[reducible] noncomputable def ec76064_1669_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_39

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_70 :
    Nat :=
  ec76064_1669_1_65 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_72 :
    Nat :=
  ec76064_1669_1_62 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_78 :
    Nat :=
  ec76064_1669_1_63 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_87 :
    Nat :=
  ec76064_1669_1_61 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_114 :
    Nat :=
  ec76064_1669_1_96 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_124 :
    Nat :=
  ec76064_1669_1_107 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_126 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_87

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_129 :
    Nat :=
  ec76064_1669_1_61 ec76064_1669_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_131 :
    Nat :=
  ec76064_1669_1_93 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_132 :
    Nat :=
  ec76064_1669_1_62 ec76064_1669_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_134 :
    Nat :=
  Nat.mul (nat_lit 70) ec76064_1669_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_137 :
    Nat :=
  ec76064_1669_1_110 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_138 :
    Nat :=
  ec76064_1669_1_112 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_145 :
    Nat :=
  ec76064_1669_1_97 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_149 :
    Nat :=
  ec76064_1669_1_63 ec76064_1669_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_150 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1669_1_70

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_172 :
    Nat :=
  ec76064_1669_1_156 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_175 :
    Nat :=
  ec76064_1669_1_96 ec76064_1669_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_176 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1669_1_137

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_180 :
    Nat :=
  ec76064_1669_1_155 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_181 :
    Nat :=
  ec76064_1669_1_97 ec76064_1669_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_182 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1669_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_184 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1669_1_132

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_185 :
    Nat :=
  ec76064_1669_1_110 ec76064_1669_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_187 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1669_1_124

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_188 :
    Nat :=
  ec76064_1669_1_93 ec76064_1669_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_190 :
    Nat :=
  ec76064_1669_1_151 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_191 :
    Nat :=
  ec76064_1669_1_154 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_193 :
    Nat :=
  ec76064_1669_1_107 ec76064_1669_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_194 :
    Nat :=
  ec76064_1669_1_112 ec76064_1669_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_200 :
    Nat :=
  ec76064_1669_1_12 ec76064_1669_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_206 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1669_1_181

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_207 :
    Nat :=
  Nat.mul (nat_lit 20493) ec76064_1669_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_209 :
    Nat :=
  ec76064_1669_1_154 ec76064_1669_1_6

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_211 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_213 :
    Nat :=
  ec76064_1669_1_107 ec76064_1669_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_214 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_1669_1_193

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_215 :
    Nat :=
  ec76064_1669_1_156 ec76064_1669_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_217 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1669_1_175

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_219 :
    Nat :=
  ec76064_1669_1_112 ec76064_1669_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_220 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1669_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_223 :
    Nat :=
  Nat.mul (nat_lit 7) ec76064_1669_1_180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_225 :
    Nat :=
  ec76064_1669_1_93 ec76064_1669_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_227 :
    Nat :=
  ec76064_1669_1_110 ec76064_1669_1_36

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_229 :
    Nat :=
  ec76064_1669_1_155 ec76064_1669_1_6

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_230 :
    Nat :=
  ec76064_1669_1_151 ec76064_1669_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_234 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1669_1_191

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_236 :
    Nat :=
  ec76064_1669_1_96 ec76064_1669_1_36

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_239 :
    Nat :=
  ec76064_1669_1_97 ec76064_1669_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_245 :
    Nat :=
  Nat.mul (nat_lit 512) ec76064_1669_1_225

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_246 :
    Nat :=
  ec76064_1669_1_151 ec76064_1669_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_249 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_1669_1_239

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_250 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_1669_1_219

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_252 :
    Nat :=
  Nat.add ec76064_1669_1_209 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_253 :
    Nat :=
  ec76064_1669_1_154 ec76064_1669_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_254 :
    Nat :=
  ec76064_1669_1_156 ec76064_1669_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_255 :
    Nat :=
  ec76064_1669_1_155 ec76064_1669_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 81)) ec76064_1669_1_211

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_260 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1669_1_253

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_261 :
    Nat :=
  ec76064_1669_1_155 ec76064_1669_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_265 :
    Nat :=
  ec76064_1669_1_156 ec76064_1669_1_83

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_267 :
    Nat :=
  Nat.mul (nat_lit 26) ec76064_1669_1_255

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_268 :
    Nat :=
  Nat.mul (nat_lit 12800) ec76064_1669_1_254

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_269 :
    Nat :=
  ec76064_1669_1_151 ec76064_1669_1_83

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_273 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec76064_1669_1_252

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_277 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_1669_1_269

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_279 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1669_1_265

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_280 :
    Nat :=
  Nat.add ec76064_1669_1_150 ec76064_1669_1_129

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_285 :
    Nat :=
  Nat.mul (nat_lit 64) ec76064_1669_1_261

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_320 :
    Nat :=
  Nat.add ec76064_1669_1_187 ec76064_1669_1_206

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_327 :
    Nat :=
  Nat.add ec76064_1669_1_185 ec76064_1669_1_236

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_328 :
    Nat :=
  Nat.add ec76064_1669_1_176 ec76064_1669_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_338 :
    Nat :=
  Nat.add ec76064_1669_1_182 ec76064_1669_1_245

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_343 :
    Nat :=
  Nat.add ec76064_1669_1_250 ec76064_1669_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_347 :
    Nat :=
  ec76064_1669_1_7 ec76064_1669_1_327

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_348 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec76064_1669_1_320

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_354 :
    Nat :=
  Nat.add ec76064_1669_1_214 ec76064_1669_1_249

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_357 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec76064_1669_1_338

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_359 :
    Nat :=
  ec76064_1669_1_1 ec76064_1669_1_343

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_369 :
    Nat :=
  Nat.add ec76064_1669_1_260 ec76064_1669_1_223

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_373 :
    Nat :=
  Nat.add ec76064_1669_1_207 ec76064_1669_1_268

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_375 :
    Nat :=
  ec76064_1669_1_7 ec76064_1669_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_387 :
    Nat :=
  Nat.add ec76064_1669_1_234 ec76064_1669_1_285

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_388 :
    Nat :=
  Nat.add ec76064_1669_1_220 ec76064_1669_1_279

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_390 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1663)) ec76064_1669_1_369

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_393 :
    Nat :=
  ec76064_1669_1_7 ec76064_1669_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_401 :
    Nat :=
  Nat.add ec76064_1669_1_277 ec76064_1669_1_246

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_402 :
    Nat :=
  ec76064_1669_1_10 ec76064_1669_1_388

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_403 :
    Nat :=
  ec76064_1669_1_12 ec76064_1669_1_387

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_423 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_424 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_426 :
    Nat :=
  ec76064_1669_1_423 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_428 :
    Nat :=
  ec76064_1669_1_424 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_1669_1_431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400

omit [Fintype I] in
theorem ec76064_1669_1_432 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400

omit [Fintype I] in
theorem ec76064_1669_1_433 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400 ec76064_1669_1_39 ec76064_1669_1_400 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_437 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_438 :
    Nat :=
  Nat.mul (nat_lit 70) ec76064_1669_1_426

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_439 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec76064_1669_1_426

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_440 :
    Nat :=
  Nat.mul (nat_lit 67108864) ec76064_1669_1_428

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_442 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_443 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_426

omit [Fintype I] in
theorem ec76064_1669_1_445 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407 ec76064_1669_1_44 ec76064_1669_1_407 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407

omit [Fintype I] in
theorem ec76064_1669_1_446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407

omit [Fintype I] in
theorem ec76064_1669_1_451 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407

omit [Fintype I] in
theorem ec76064_1669_1_455 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_453 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1669_1_453

omit [Fintype I] in
theorem ec76064_1669_1_459 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1669_1_453

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_461 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_462 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_466 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 439799530127359)) ec76064_1669_1_443

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_467 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_468 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1669_1_462

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_471 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_1669_1_461

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_472 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_478 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_482 :
    Nat :=
  Nat.add ec76064_1669_1_401 ec76064_1669_1_215

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_483 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_488 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_489 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_490 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279999)) ec76064_1669_1_482

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_493 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_494 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_1669_1_489

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_495 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_496 :
    Nat :=
  Nat.add ec76064_1669_1_403 ec76064_1669_1_259

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_498 :
    Nat :=
  Nat.add ec76064_1669_1_273 ec76064_1669_1_390

omit [Fintype I] in
theorem ec76064_1669_1_512 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452

omit [Fintype I] in
theorem ec76064_1669_1_513 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 ec76064_1669_1_133 ec76064_1669_1_452 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452

omit [Fintype I] in
theorem ec76064_1669_1_515 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) ec76064_1669_1_81 (ec76064_1669_1_465 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B)

omit [Fintype I] in
theorem ec76064_1669_1_519 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_81 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B)

omit [Fintype I] in
theorem ec76064_1669_1_520 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_521 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_256

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_524 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_256

omit [Fintype I] in
theorem ec76064_1669_1_526 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B)

omit [Fintype I] in
theorem ec76064_1669_1_527 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_81 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B)

omit [Fintype I] in
theorem ec76064_1669_1_529 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_66 d) :=
  fun (B : Real) ↦ ec76064_1669_1_123 (ec76064_1669_1_473 B)

omit [Fintype I] in
theorem ec76064_1669_1_530 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_66 d) :=
  fun (B : Real) ↦ ec76064_1669_1_127 (ec76064_1669_1_473 B)

omit [Fintype I] in
theorem ec76064_1669_1_533 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_516 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_516 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1669_1_516 B)

omit [Fintype I] in
theorem ec76064_1669_1_535 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_523 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1669_1_523 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1669_1_523

omit [Fintype I] in
theorem ec76064_1669_1_536 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_516 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_516 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1669_1_516 B)

omit [Fintype I] in
theorem ec76064_1669_1_537 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_516 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_516 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1669_1_516 B)

omit [Fintype I] in
theorem ec76064_1669_1_538 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B) ec76064_1669_1_66 (ec76064_1669_1_473 B) :=
  fun (B : Real) ↦ ec76064_1669_1_116 (ec76064_1669_1_473 B)

omit [Fintype I] in
theorem ec76064_1669_1_539 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B) d t :=
  fun (B : Real) ↦ ec76064_1669_1_140 (ec76064_1669_1_473 B)

omit [Fintype I] in
theorem ec76064_1669_1_541 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_531 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_531 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1669_1_531 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_542 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_266

omit [Fintype I] in
theorem ec76064_1669_1_543 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476 d t :=
  ec76064_1669_1_140 ec76064_1669_1_476

omit [Fintype I] in
theorem ec76064_1669_1_548 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_66 d) :=
  ec76064_1669_1_127 ec76064_1669_1_476

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_550 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_266

omit [Fintype I] in
theorem ec76064_1669_1_555 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_531 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_531 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1669_1_531 B)

omit [Fintype I] in
theorem ec76064_1669_1_557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_66 d) :=
  ec76064_1669_1_123 ec76064_1669_1_476

omit [Fintype I] in
theorem ec76064_1669_1_560 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476 ec76064_1669_1_66 ec76064_1669_1_476 :=
  ec76064_1669_1_116 ec76064_1669_1_476

omit [Fintype I] in
theorem ec76064_1669_1_565 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_556 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_556 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1669_1_556

omit [Fintype I] in
theorem ec76064_1669_1_566 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_556 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1669_1_556 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1669_1_556

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_568 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_282

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_569 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_282

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_570 :
    Nat :=
  Nat.mul (nat_lit 65536) ec76064_1669_1_542

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_575 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_1669_1_568

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_576 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_577 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_578 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_308

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_579 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_308

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_582 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_585 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_589 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_340

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_590 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_340

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_592 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_594 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_595 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_367

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_597 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_367

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_607 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_611 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_620 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_395

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_621 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_395

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_623 :
    Nat :=
  ec76064_1669_1_423 ec76064_1669_1_416

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_625 :
    Nat :=
  ec76064_1669_1_424 ec76064_1669_1_416

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_626 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_1669_1_621

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_647 :
    Nat :=
  Nat.add ec76064_1669_1_442 ec76064_1669_1_472

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_648 :
    Nat :=
  Nat.add ec76064_1669_1_468 ec76064_1669_1_438

omit [Fintype I] in
theorem ec76064_1669_1_649 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_122 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)

omit [Fintype I] in
theorem ec76064_1669_1_650 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)

omit [Fintype I] in
theorem ec76064_1669_1_652 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_122 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)

omit [Fintype I] in
theorem ec76064_1669_1_653 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) ec76064_1669_1_122 (ec76064_1669_1_634 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)

omit [Fintype I] in
theorem ec76064_1669_1_654 :
    ∀ (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.add k l) (Bool.or s t) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_651 B)

omit [Fintype I] in
theorem ec76064_1669_1_655 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_651 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_651 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1669_1_651 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_656 :
    Nat :=
  Nat.add ec76064_1669_1_437 ec76064_1669_1_483

omit [Fintype I] in
theorem ec76064_1669_1_657 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_651 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_651 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1669_1_651 B)

omit [Fintype I] in
theorem ec76064_1669_1_658 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_651 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_651 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.add k l) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1669_1_651 B)

omit [Fintype I] in
theorem ec76064_1669_1_660 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_651 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1669_1_651 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_661 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071)) ec76064_1669_1_648

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_664 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_656

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_665 :
    Nat :=
  Nat.add ec76064_1669_1_521 ec76064_1669_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_666 :
    Nat :=
  Nat.add ec76064_1669_1_440 ec76064_1669_1_521

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_667 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553524)) ec76064_1669_1_666

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_668 :
    Nat :=
  Nat.add ec76064_1669_1_478 ec76064_1669_1_494

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_670 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_668

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_671 :
    Nat :=
  Nat.add ec76064_1669_1_524 ec76064_1669_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_674 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_671

omit [Fintype I] in
theorem ec76064_1669_1_676 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400 ec76064_1669_1_22 ec76064_1669_1_158 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400 ec76064_1669_1_22 ec76064_1669_1_276 ec76064_1669_1_158 ec76064_1669_1_433

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_677 :
    Nat :=
  Nat.add ec76064_1669_1_495 ec76064_1669_1_578

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_678 :
    Nat :=
  Nat.add ec76064_1669_1_575 ec76064_1669_1_550

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_679 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_677

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_683 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199)) ec76064_1669_1_678

omit [Fintype I] in
theorem ec76064_1669_1_684 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407 ec76064_1669_1_24 ec76064_1669_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407 ec76064_1669_1_24 ec76064_1669_1_296 ec76064_1669_1_162 ec76064_1669_1_445

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_686 :
    Nat :=
  Nat.add ec76064_1669_1_621 ec76064_1669_1_471

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_690 :
    Nat :=
  Nat.add ec76064_1669_1_579 ec76064_1669_1_576

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_691 :
    Nat :=
  Nat.add ec76064_1669_1_467 ec76064_1669_1_623

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_693 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_691

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_694 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_690

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_696 :
    Nat :=
  Nat.add ec76064_1669_1_582 ec76064_1669_1_590

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_698 :
    Nat :=
  Nat.add ec76064_1669_1_620 ec76064_1669_1_569

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_699 :
    Nat :=
  Nat.add ec76064_1669_1_585 ec76064_1669_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_700 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_699

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_701 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39321599)) ec76064_1669_1_698

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_702 :
    Nat :=
  Nat.add ec76064_1669_1_589 ec76064_1669_1_607

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_703 :
    Nat :=
  Nat.add ec76064_1669_1_594 ec76064_1669_1_597

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_704 :
    Nat :=
  Nat.add ec76064_1669_1_661 ec76064_1669_1_466

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_705 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_703

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_706 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_702

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_712 :
    Nat :=
  Nat.add ec76064_1669_1_611 ec76064_1669_1_626

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_714 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_712

omit [Fintype I] in
theorem ec76064_1669_1_715 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) ec76064_1669_1_37 (ec76064_1669_1_404 B) :=
  fun (B : Real) ↦ ec76064_1669_1_526 B ec76064_1669_1_37 (ec76064_1669_1_15 B) (ec76064_1669_1_404 B) (ec76064_1669_1_515 B)

omit [Fintype I] in
theorem ec76064_1669_1_716 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B) ec76064_1669_1_47 ec76064_1669_1_414 :=
  fun (B : Real) ↦ ec76064_1669_1_539 B ec76064_1669_1_47 (ec76064_1669_1_15 B) ec76064_1669_1_414 (ec76064_1669_1_538 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_717 :
    Nat :=
  Nat.add ec76064_1669_1_570 ec76064_1669_1_665

omit [Fintype I] in
theorem ec76064_1669_1_718 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476 ec76064_1669_1_47 ec76064_1669_1_415 :=
  ec76064_1669_1_543 ec76064_1669_1_47 ec76064_1669_1_29 ec76064_1669_1_415 ec76064_1669_1_560

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_721 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec76064_1669_1_717

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_722 :
    Nat :=
  Nat.add ec76064_1669_1_595 ec76064_1669_1_647

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_723 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_722

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_727 :
    Nat :=
  Nat.add ec76064_1669_1_577 ec76064_1669_1_696

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_728 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_727

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_730 :
    Nat :=
  Nat.add ec76064_1669_1_625 ec76064_1669_1_686

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_731 :
    Nat :=
  ec76064_1669_1_0 ec76064_1669_1_730

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_735 :
    Nat :=
  Nat.add ec76064_1669_1_670 ec76064_1669_1_679

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_741 :
    Nat :=
  Nat.add ec76064_1669_1_674 ec76064_1669_1_694

omit [Fintype I] in
theorem ec76064_1669_1_742 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B) ec76064_1669_1_16 ec76064_1669_1_164 :=
  fun (B : Real) ↦ ec76064_1669_1_526 B ec76064_1669_1_16 (ec76064_1669_1_289 B) ec76064_1669_1_164 (ec76064_1669_1_715 B)

omit [Fintype I] in
theorem ec76064_1669_1_743 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 (ec76064_1669_1_473 B) ec76064_1669_1_23 ec76064_1669_1_169 :=
  fun (B : Real) ↦ ec76064_1669_1_539 B ec76064_1669_1_23 ec76064_1669_1_291 ec76064_1669_1_169 (ec76064_1669_1_716 B)

omit [Fintype I] in
theorem ec76064_1669_1_746 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 ec76064_1669_1_476 ec76064_1669_1_23 ec76064_1669_1_332 :=
  ec76064_1669_1_543 ec76064_1669_1_23 ec76064_1669_1_52 ec76064_1669_1_332 ec76064_1669_1_718

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_751 :
    Nat :=
  Nat.add ec76064_1669_1_683 ec76064_1669_1_700

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_752 :
    Nat :=
  Nat.add ec76064_1669_1_723 ec76064_1669_1_664

omit [Fintype I] in
theorem ec76064_1669_1_753 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) ec76064_1669_1_67 ec76064_1669_1_491 :=
  fun (B : Real) ↦ ec76064_1669_1_650 B ec76064_1669_1_67 (ec76064_1669_1_289 B) ec76064_1669_1_491 (ec76064_1669_1_653 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_756 :
    Nat :=
  Nat.add ec76064_1669_1_705 ec76064_1669_1_714

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_758 :
    Nat :=
  Nat.add ec76064_1669_1_667 ec76064_1669_1_731

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_777 :
    Nat :=
  Nat.add ec76064_1669_1_693 ec76064_1669_1_735

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_779 :
    Nat :=
  Nat.add ec76064_1669_1_721 ec76064_1669_1_728

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_781 :
    Nat :=
  Nat.add ec76064_1669_1_704 ec76064_1669_1_741

omit [Fintype I] in
theorem ec76064_1669_1_782 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) ec76064_1669_1_31 ec76064_1669_1_319 :=
  fun (B : Real) ↦ ec76064_1669_1_650 B ec76064_1669_1_31 ec76064_1669_1_296 ec76064_1669_1_319 (ec76064_1669_1_753 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_786 :
    Nat :=
  Nat.add ec76064_1669_1_706 ec76064_1669_1_756

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_787 :
    Nat :=
  Nat.add ec76064_1669_1_701 ec76064_1669_1_758

omit [Fintype I] in
theorem ec76064_1669_1_791 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B) ec76064_1669_1_6 ec76064_1669_1_173 :=
  fun (B : Real) ↦ ec76064_1669_1_650 B ec76064_1669_1_6 ec76064_1669_1_108 ec76064_1669_1_173 (ec76064_1669_1_782 B)

omit [Fintype I] in
theorem ec76064_1669_1_793 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)) ec76064_1669_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_122 (nat_lit 1)) :=
  fun (B : Real) ↦ ec76064_1669_1_649 B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) (ec76064_1669_1_791 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_794 :
    Nat :=
  Nat.add ec76064_1669_1_752 ec76064_1669_1_777

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_797 :
    Nat :=
  Nat.add ec76064_1669_1_751 ec76064_1669_1_786

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_800 :
    Nat :=
  Nat.add ec76064_1669_1_779 ec76064_1669_1_787

omit [Fintype I] in
theorem ec76064_1669_1_806 :
    ∀ (L : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 d) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)

omit [Fintype I] in
theorem ec76064_1669_1_807 :
    ∀ (L : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) d t :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)

omit [Fintype I] in
theorem ec76064_1669_1_808 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_420 (ec76064_1669_1_804 L B) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)

omit [Fintype I] in
theorem ec76064_1669_1_809 :
    ∀ (L : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 d) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)

omit [Fintype I] in
theorem ec76064_1669_1_811 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_812 :
    ∀ (L : Nat) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_813 :
    ∀ (L : Nat) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ n) k) s :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_815 :
    ∀ (L : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_816 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add k l) Bool.true :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_817 :
    ∀ (L : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_1669_1_810 L B)

omit [Fintype I] in
theorem ec76064_1669_1_818 :
    ∀ (L : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1669_1_810 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_820 :
    Nat :=
  Nat.add ec76064_1669_1_781 ec76064_1669_1_797

omit [Fintype I] in
theorem ec76064_1669_1_821 :
    ∀ (L : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) ec76064_1669_1_52 ec76064_1669_1_426 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1669_1_52) (Nat.mul n ec76064_1669_1_426) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_815 L B ec76064_1669_1_52 ec76064_1669_1_426

omit [Fintype I] in
theorem ec76064_1669_1_822 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_276 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400 (Nat.add ec76064_1669_1_200 ec76064_1669_1_280) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_276 (nat_lit 0) (ec76064_1669_1_65 ec76064_1669_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1669_1_434) (ec76064_1669_1_431 ec76064_1669_1_22 ec76064_1669_1_276 ec76064_1669_1_158 ec76064_1669_1_433) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1669_1_434 ec76064_1669_1_200 ec76064_1669_1_280 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1669_1_434 ec76064_1669_1_126 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1669_1_434 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 (nat_lit 0) ec76064_1669_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1669_1_434) (ec76064_1669_1_432 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_1669_1_676) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1669_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_1669_1_52) ec76064_1669_1_276 ec76064_1669_1_150 ec76064_1669_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1669_1_434 ec76064_1669_1_52 ec76064_1669_1_70 (nat_lit 10) (ec76064_1669_1_431 (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_1669_1_676)) (ec76064_1669_1_432 ec76064_1669_1_22 ec76064_1669_1_276 ec76064_1669_1_158 ec76064_1669_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_1669_1_276 ec76064_1669_1_52 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_1669_1_823 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1669_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec76064_1669_1_276 B hB ec76064_1669_1_822

omit [Fintype I] in
theorem ec76064_1669_1_824 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1669_1_46) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ (ec76064_1669_1_196 B).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_276 B ec76064_1669_1_822 hB)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_825 :
    Nat :=
  Nat.add ec76064_1669_1_794 ec76064_1669_1_800

omit [Fintype I] in
theorem ec76064_1669_1_831 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_416 (ec76064_1669_1_803 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_416 (ec76064_1669_1_272 L) (ec76064_1669_1_803 L B) (ec76064_1669_1_808 L B)

omit [Fintype I] in
theorem ec76064_1669_1_837 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_395 (ec76064_1669_1_802 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_395 (ec76064_1669_1_58 L) (ec76064_1669_1_802 L B) (ec76064_1669_1_831 L B)

omit [Fintype I] in
theorem ec76064_1669_1_845 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_386 (ec76064_1669_1_801 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_386 (ec76064_1669_1_305 L) (ec76064_1669_1_801 L B) (ec76064_1669_1_837 L B)

omit [Fintype I] in
theorem ec76064_1669_1_846 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_367 (ec76064_1669_1_799 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_367 (ec76064_1669_1_499 L) (ec76064_1669_1_799 L B) (ec76064_1669_1_845 L B)

omit [Fintype I] in
theorem ec76064_1669_1_854 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_349 (ec76064_1669_1_796 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_349 (ec76064_1669_1_525 L) (ec76064_1669_1_796 L B) (ec76064_1669_1_846 L B)

omit [Fintype I] in
theorem ec76064_1669_1_872 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_340 (ec76064_1669_1_795 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_340 (ec76064_1669_1_309 L) (ec76064_1669_1_795 L B) (ec76064_1669_1_854 L B)

omit [Fintype I] in
theorem ec76064_1669_1_873 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_309 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_340) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_340 (ec76064_1669_1_309 L) (ec76064_1669_1_795 L B) (ec76064_1669_1_854 L B)

omit [Fintype I] in
theorem ec76064_1669_1_882 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_517 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_322) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_322 (ec76064_1669_1_517 L) (ec76064_1669_1_792 L B) (ec76064_1669_1_872 L B)

omit [Fintype I] in
theorem ec76064_1669_1_884 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_322 (ec76064_1669_1_792 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_322 (ec76064_1669_1_517 L) (ec76064_1669_1_792 L B) (ec76064_1669_1_872 L B)

omit [Fintype I] in
theorem ec76064_1669_1_889 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_309 L) ec76064_1669_1_590 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_517 L) (ec76064_1669_1_309 L)) (Nat.add ec76064_1669_1_582 ec76064_1669_1_590) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_811 L B (ec76064_1669_1_517 L) (ec76064_1669_1_309 L) ec76064_1669_1_582 ec76064_1669_1_590 (ec76064_1669_1_882 L B)

omit [Fintype I] in
theorem ec76064_1669_1_896 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_308 (ec76064_1669_1_788 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_308 (ec76064_1669_1_631 L) (ec76064_1669_1_788 L B) (ec76064_1669_1_884 L B)

omit [Fintype I] in
theorem ec76064_1669_1_904 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_638 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_298) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_298 (ec76064_1669_1_638 L) (ec76064_1669_1_778 L B) (ec76064_1669_1_896 L B)

omit [Fintype I] in
theorem ec76064_1669_1_905 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_298 (ec76064_1669_1_778 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_298 (ec76064_1669_1_638 L) (ec76064_1669_1_778 L B) (ec76064_1669_1_896 L B)

omit [Fintype I] in
theorem ec76064_1669_1_909 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_282 (ec76064_1669_1_763 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_282 (ec76064_1669_1_15 B) (ec76064_1669_1_763 L B) (ec76064_1669_1_905 L B)

omit [Fintype I] in
theorem ec76064_1669_1_911 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_517 L) (ec76064_1669_1_309 L)) ec76064_1669_1_696 → @Eq.{1} Real (ec76064_1669_1_638 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_517 L) (ec76064_1669_1_309 L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_577 ec76064_1669_1_696) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_638 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_517 L) (ec76064_1669_1_309 L)) ec76064_1669_1_577 ec76064_1669_1_696 (ec76064_1669_1_904 L B)

omit [Fintype I] in
theorem ec76064_1669_1_915 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_266 (ec76064_1669_1_755 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_266 (ec76064_1669_1_289 B) (ec76064_1669_1_755 L B) (ec76064_1669_1_909 L B)

omit [Fintype I] in
theorem ec76064_1669_1_916 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_289 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_266) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_266 (ec76064_1669_1_289 B) (ec76064_1669_1_755 L B) (ec76064_1669_1_909 L B)

omit [Fintype I] in
theorem ec76064_1669_1_925 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_1669_1_289 B))) (Nat.mul (nat_lit 65536) ec76064_1669_1_542) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_818 L B (ec76064_1669_1_289 B) ec76064_1669_1_542 (nat_lit 65536) (ec76064_1669_1_916 L B)

omit [Fintype I] in
theorem ec76064_1669_1_927 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_271 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_256) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_256 (ec76064_1669_1_271 B) (ec76064_1669_1_750 L B) (ec76064_1669_1_915 L B)

omit [Fintype I] in
theorem ec76064_1669_1_928 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_256 (ec76064_1669_1_750 L B) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_256 (ec76064_1669_1_271 B) (ec76064_1669_1_750 L B) (ec76064_1669_1_915 L B)

omit [Fintype I] in
theorem ec76064_1669_1_931 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_271 B) ec76064_1669_1_103) ec76064_1669_1_665 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_1669_1_289 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_271 B) ec76064_1669_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_570 ec76064_1669_1_665) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_816 L B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_1669_1_289 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_271 B) ec76064_1669_1_103) ec76064_1669_1_570 ec76064_1669_1_665 (ec76064_1669_1_925 L B)

omit [Fintype I] in
theorem ec76064_1669_1_932 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) ec76064_1669_1_103 ec76064_1669_1_439 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_271 B) ec76064_1669_1_103) (Nat.add ec76064_1669_1_521 ec76064_1669_1_439) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_811 L B (ec76064_1669_1_271 B) ec76064_1669_1_103 ec76064_1669_1_521 ec76064_1669_1_439 (ec76064_1669_1_927 L B)

omit [Fintype I] in
theorem ec76064_1669_1_935 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_212 (ec76064_1669_1_734 L) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_212 (ec76064_1669_1_297 B) (ec76064_1669_1_734 L) (ec76064_1669_1_928 L B)

omit [Fintype I] in
theorem ec76064_1669_1_942 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_159 (ec76064_1669_1_724 L) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_159 (ec76064_1669_1_355 L) (ec76064_1669_1_724 L) (ec76064_1669_1_935 L B)

omit [Fintype I] in
theorem ec76064_1669_1_943 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_355 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_159) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_159 (ec76064_1669_1_355 L) (ec76064_1669_1_724 L) (ec76064_1669_1_935 L B)

omit [Fintype I] in
theorem ec76064_1669_1_944 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_355 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_159) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_159 (ec76064_1669_1_355 L) (ec76064_1669_1_724 L) (ec76064_1669_1_935 L B)

omit [Fintype I] in
theorem ec76064_1669_1_946 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_355 L))) (Nat.mul (nat_lit 4) ec76064_1669_1_488) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1759199644876800) ec76064_1669_1_420 (Nat.add (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec76064_1669_1_488) ec76064_1669_1_521)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) Bool.true → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_271 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_355 L)) :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) (ec76064_1669_1_271 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_355 L)) ec76064_1669_1_521 (Nat.mul (nat_lit 4) ec76064_1669_1_488) (ec76064_1669_1_927 L B)

omit [Fintype I] in
theorem ec76064_1669_1_947 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_355 L))) (Nat.mul (nat_lit 4) ec76064_1669_1_488) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_818 L B (ec76064_1669_1_355 L) ec76064_1669_1_488 (nat_lit 4) (ec76064_1669_1_944 L B)

omit [Fintype I] in
theorem ec76064_1669_1_948 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_1669_1_355 L)) (Nat.mul (nat_lit 2) ec76064_1669_1_489) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_815 L B (ec76064_1669_1_355 L) ec76064_1669_1_489 (nat_lit 2) (ec76064_1669_1_943 L B)

omit [Fintype I] in
theorem ec76064_1669_1_950 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_113 (ec76064_1669_1_692 L) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_113 (ec76064_1669_1_448 L) (ec76064_1669_1_692 L) (ec76064_1669_1_942 L B)

omit [Fintype I] in
theorem ec76064_1669_1_951 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_448 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_113) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_113 (ec76064_1669_1_448 L) (ec76064_1669_1_692 L) (ec76064_1669_1_942 L B)

omit [Fintype I] in
theorem ec76064_1669_1_955 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_68 (ec76064_1669_1_641 L) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_68 (ec76064_1669_1_380 L) (ec76064_1669_1_641 L) (ec76064_1669_1_950 L B)

omit [Fintype I] in
theorem ec76064_1669_1_960 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_365 L) ec76064_1669_1_494 → @Eq.{1} Real (ec76064_1669_1_448 L) (ec76064_1669_1_365 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_478 ec76064_1669_1_494) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_448 L) (ec76064_1669_1_365 L) ec76064_1669_1_478 ec76064_1669_1_494 (ec76064_1669_1_951 L B)

omit [Fintype I] in
theorem ec76064_1669_1_963 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_30 (ec76064_1669_1_554 L) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_30 ec76064_1669_1_296 (ec76064_1669_1_554 L) (ec76064_1669_1_955 L B)

omit [Fintype I] in
theorem ec76064_1669_1_966 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_517 L) (ec76064_1669_1_309 L)) (Nat.add ec76064_1669_1_582 ec76064_1669_1_590) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_889 L B (ec76064_1669_1_873 L B)

omit [Fintype I] in
theorem ec76064_1669_1_968 :
    ∀ (L : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B) ec76064_1669_1_9 ec76064_1669_1_195 :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_807 L B ec76064_1669_1_9 (ec76064_1669_1_430 L) ec76064_1669_1_195 (ec76064_1669_1_963 L B)

omit [Fintype I] in
theorem ec76064_1669_1_973 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) ec76064_1669_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 (nat_lit 1)) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1759199644876800)) (ec76064_1669_1_968 L B)

omit [Fintype I] in
theorem ec76064_1669_1_974 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1669_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 (nat_lit 1)) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1759199644876800)) (ec76064_1669_1_968 L B)

omit [Fintype I] in
theorem ec76064_1669_1_980 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec76064_1669_1_52) (Nat.mul (nat_lit 1048576) ec76064_1669_1_426) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_821 L B (nat_lit 1048576) (ec76064_1669_1_973 L B)

omit [Fintype I] in
theorem ec76064_1669_1_981 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 67108864) ec76064_1669_1_52)) (Nat.mul (nat_lit 67108864) ec76064_1669_1_428) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_818 L B ec76064_1669_1_52 ec76064_1669_1_428 (nat_lit 67108864) (ec76064_1669_1_974 L B)

omit [Fintype I] in
theorem ec76064_1669_1_985 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_271 B) ec76064_1669_1_521 → @LT.lt.{0} Real Real.instLT ec76064_1669_1_102 (ec76064_1669_1_271 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_440 ec76064_1669_1_521) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_816 L B ec76064_1669_1_102 (ec76064_1669_1_271 B) ec76064_1669_1_440 ec76064_1669_1_521 (ec76064_1669_1_981 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1005 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_638 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_517 L) (ec76064_1669_1_309 L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_577 ec76064_1669_1_696) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_911 L B (ec76064_1669_1_966 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1007 :
    ∀ (L : Nat) (B : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1759199644876800) ec76064_1669_1_420 (Nat.add (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec76064_1669_1_488) ec76064_1669_1_521)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) Bool.true → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_271 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_355 L)) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_946 L B (ec76064_1669_1_947 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1008 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1759199644876800) ec76064_1669_1_420 (Nat.add (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) (Nat.mul (Nat.succ (nat_lit 6553599)) (Nat.add (Nat.mul (nat_lit 4) ec76064_1669_1_488) ec76064_1669_1_521)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) Bool.true → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_271 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_355 L)) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1007 L B (nat_lit 6553599)

omit [Fintype I] in
theorem ec76064_1669_1_1009 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) Bool.true → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_271 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_1669_1_355 L)) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1008 L B (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_1669_1_1010 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_448 L) (ec76064_1669_1_365 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_478 ec76064_1669_1_494) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_960 L B (ec76064_1669_1_948 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1011 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_478 ec76064_1669_1_494) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1010 L B (ec76064_1669_1_278 L (ec76064_1669_1_283 L) (ec76064_1669_1_59 L) (ec76064_1669_1_448 L) (ec76064_1669_1_365 L) (ec76064_1669_1_463 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec76064_1669_1_272 L) (nat_lit 2) (ec76064_1669_1_28 L) (ec76064_1669_1_355 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_1669_1_355 L))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_1669_1_283 L) (ec76064_1669_1_28 L) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec76064_1669_1_106 (ec76064_1669_1_28 L) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec76064_1669_1_32))))

omit [Fintype I] in
theorem ec76064_1669_1_1012 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_668) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_668 Bool.false (nat_lit 13107199) (ec76064_1669_1_1011 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1013 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT ec76064_1669_1_102 (ec76064_1669_1_271 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_440 ec76064_1669_1_521) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_985 L B (ec76064_1669_1_927 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1014 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_271 B) ec76064_1669_1_103) (Nat.add ec76064_1669_1_521 ec76064_1669_1_439) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_932 L B (ec76064_1669_1_980 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1015 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_679 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_670 ec76064_1669_1_679) (Bool.or Bool.false Bool.true) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_670 ec76064_1669_1_679 Bool.false Bool.true (ec76064_1669_1_1012 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1031 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_1669_1_289 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_271 B) ec76064_1669_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_570 ec76064_1669_1_665) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_931 L B (ec76064_1669_1_1014 L B)

omit [Fintype I] in
theorem ec76064_1803_1_46 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_53

omit [Fintype I] in
theorem ec76064_1803_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) ec76064_1803_1_53), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 s ec76064_1803_1_53 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6103052) ec76064_1803_1_53

omit [Fintype I] in
theorem ec76064_1803_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) ec76064_1803_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6103052) ec76064_1803_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_126 :
    Nat :=
  ec76064_1803_1_94 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_127 :
    Nat :=
  ec76064_1803_1_96 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_129 :
    Nat :=
  ec76064_1803_1_86 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_136 :
    Nat :=
  ec76064_1803_1_88 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_1803_1_137 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) ec76064_1803_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6103052) ec76064_1803_1_53

omit [Fintype I] in
theorem ec76064_1803_1_141 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) ec76064_1803_1_53) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6103052) ec76064_1803_1_53 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6103052) ec76064_1803_1_53

omit [Fintype I] in
theorem ec76064_1803_1_157 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) ec76064_1803_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6103052) ec76064_1803_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_204 :
    Nat :=
  ec76064_1803_1_181 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_1803_1_214 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1803_1_125) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8788) ec76064_1803_1_125 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8788) ec76064_1803_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_215 :
    Nat :=
  ec76064_1803_1_96 ec76064_1803_1_41

omit [Fintype I] in
theorem ec76064_1803_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1803_1_125), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 s ec76064_1803_1_125 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8788) ec76064_1803_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_220 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_1803_1_129

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_226 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_236 :
    Nat :=
  ec76064_1803_1_94 ec76064_1803_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_243 :
    Nat :=
  ec76064_1803_1_198 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_244 :
    Nat :=
  Nat.mul (nat_lit 1525753) ec76064_1803_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_245 :
    Nat :=
  ec76064_1803_1_88 ec76064_1803_1_16

omit [Fintype I] in
theorem ec76064_1803_1_248 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1803_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8788) ec76064_1803_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_250 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_136

omit [Fintype I] in
theorem ec76064_1803_1_255 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1803_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8788) ec76064_1803_1_125

omit [Fintype I] in
theorem ec76064_1803_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1803_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8788) ec76064_1803_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_298 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_236

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_310 :
    Nat :=
  ec76064_1803_1_198 ec76064_1803_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_330 :
    Nat :=
  ec76064_1803_1_181 ec76064_1803_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_359 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1803_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_381 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1803_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_384 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec76064_1803_1_250

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_389 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1525752)) ec76064_1803_1_226

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_390 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 215032)) ec76064_1803_1_226

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_391 :
    Nat → Nat :=
  Nat.add ec76064_1803_1_359

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_410 :
    Nat :=
  Nat.mul (nat_lit 512) ec76064_1803_1_330

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_455 :
    Nat :=
  ec76064_1803_1_198 ec76064_1803_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_459 :
    Nat :=
  ec76064_1803_1_181 ec76064_1803_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_484 :
    Nat :=
  Nat.mul (nat_lit 512) ec76064_1803_1_459

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_546 :
    Nat :=
  Nat.add ec76064_1803_1_220 ec76064_1803_1_245

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_554 :
    Nat :=
  Nat.add ec76064_1803_1_244 ec76064_1803_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_568 :
    Nat → Nat :=
  Nat.add ec76064_1803_1_554

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_599 :
    Nat :=
  Nat.add ec76064_1803_1_455 ec76064_1803_1_330

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_603 :
    Nat :=
  ec76064_1803_1_391 ec76064_1803_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_609 :
    Nat :=
  Nat.add ec76064_1803_1_310 ec76064_1803_1_459

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_627 :
    Nat :=
  ec76064_1803_1_391 ec76064_1803_1_484

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_637 :
    Nat :=
  ec76064_1803_1_32 ec76064_1803_1_599

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_638 :
    Nat :=
  ec76064_1803_1_32 ec76064_1803_1_609

omit [Fintype I] in
theorem ec76064_1803_1_794 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749 ec76064_1803_1_49 ec76064_1803_1_749 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749

omit [Fintype I] in
theorem ec76064_1803_1_840 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B) ec76064_1803_1_125 (ec76064_1803_1_776 B) :=
  fun (B : Real) ↦ ec76064_1803_1_219 (ec76064_1803_1_776 B)

omit [Fintype I] in
theorem ec76064_1803_1_851 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B) d t :=
  fun (B : Real) ↦ ec76064_1803_1_255 (ec76064_1803_1_776 B)

omit [Fintype I] in
theorem ec76064_1803_1_859 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781 ec76064_1803_1_125 ec76064_1803_1_781 :=
  ec76064_1803_1_219 ec76064_1803_1_781

omit [Fintype I] in
theorem ec76064_1803_1_880 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781 d t :=
  ec76064_1803_1_255 ec76064_1803_1_781

omit [Fintype I] in
theorem ec76064_1803_1_906 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_113 (ec76064_1803_1_824 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_919 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_113 (ec76064_1803_1_860 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1074 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749 ec76064_1803_1_16 ec76064_1803_1_463 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_749 ec76064_1803_1_16 ec76064_1803_1_595 ec76064_1803_1_463 ec76064_1803_1_794

omit [Fintype I] in
theorem ec76064_1803_1_1099 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B) ec76064_1803_1_82 ec76064_1803_1_728 :=
  fun (B : Real) ↦ ec76064_1803_1_851 B ec76064_1803_1_82 (ec76064_1803_1_13 B) ec76064_1803_1_728 (ec76064_1803_1_840 B)

omit [Fintype I] in
theorem ec76064_1803_1_1102 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781 ec76064_1803_1_82 ec76064_1803_1_728 :=
  ec76064_1803_1_880 ec76064_1803_1_82 ec76064_1803_1_45 ec76064_1803_1_728 ec76064_1803_1_859

omit [Fintype I] in
theorem ec76064_1803_1_1111 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) ec76064_1803_1_41 ec76064_1803_1_353 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_137 (ec76064_1803_1_824 I ec_h0) ec76064_1803_1_41 (ec76064_1803_1_730 I ec_h0) ec76064_1803_1_353 (ec76064_1803_1_906 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1114 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) ec76064_1803_1_41 ec76064_1803_1_353 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_137 (ec76064_1803_1_860 I ec_h0) ec76064_1803_1_41 (ec76064_1803_1_735 I ec_h0) ec76064_1803_1_353 (ec76064_1803_1_919 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1141 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B) ec76064_1803_1_18 ec76064_1803_1_339 :=
  fun (B : Real) ↦ ec76064_1803_1_851 B ec76064_1803_1_18 ec76064_1803_1_558 ec76064_1803_1_339 (ec76064_1803_1_1099 B)

omit [Fintype I] in
theorem ec76064_1803_1_1147 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781 ec76064_1803_1_18 ec76064_1803_1_339 :=
  ec76064_1803_1_880 ec76064_1803_1_18 ec76064_1803_1_558 ec76064_1803_1_339 ec76064_1803_1_1102

omit [Fintype I] in
theorem ec76064_1803_1_1283 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_919 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1322 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) ec76064_1803_1_41 ec76064_1803_1_353 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1114 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1376 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) ec76064_1803_1_53 (ec76064_1803_1_824 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_906 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1429 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_542 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1803_1_1392 I ec_h0)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec76064_1803_1_542 B) (ec76064_1803_1_1392 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_1803_1_1392 I ec_h0) (ec76064_1803_1_542 B) h) (ec76064_1803_1_547 B).1

omit [Fintype I] in
theorem ec76064_1803_1_1430 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B)) → @LE.le.{0} Real Real.instLE (ec76064_1803_1_567 B) (ec76064_1803_1_1284 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1803_1_813 I ec_h0) (ec76064_1803_1_542 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec76064_1803_1_567 B) (ec76064_1803_1_1284 I ec_h0) (ec76064_1803_1_1429 I ec_h0 B h)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_2162_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec76064_2162_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41904) ec76064_2162_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76064_2162_1_7

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) ec76064_2162_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) ec76064_2162_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) ec76064_2162_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec76064_2162_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec76064_2162_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) ec76064_2162_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9360) ec76064_2162_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec76064_2162_1_47

omit [Fintype I] in
theorem ec76064_3062_1_747 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_531 m K) ec76064_3062_1_400) (ec76064_3062_1_531 m K) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec76064_3062_1_531 m K) ec76064_3062_1_400 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec76064_3062_1_373 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

omit [Fintype I] in
theorem ec76064_3062_1_866 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 1) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_3062_1_704 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec76064_3062_1_531 m K))) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_3062_1_704 m K) (ec76064_3062_1_531 m K) Bool.false (nat_lit 1) (nat_lit 1) (ec76064_3062_1_747 m K)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_396 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70422_1646_1_388

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_402 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1646_1_388

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_409 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1646_1_388

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_410 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70422_1646_1_388

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_413 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1646_1_388

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_499 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1646_1_133 ec70422_1646_1_396

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_501 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_141 I ec_h0) ec70422_1646_1_402

omit [Fintype I] in
theorem ec70422_1646_1_556 :
    ∀ (n y : Real), @LT.lt.{0} Real Real.instLT (ec70422_1646_1_527 n) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_527 n) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_527 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec70422_1646_1_527 n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingSeed
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Input to the single-target gluing construction

A large counterexample gives an integer label `z₀` at height scale `H`, with a
subtuple avoiding small equations and small labels lifting the target. For each
finite set of such labels and arbitrarily large primes, a nonzero polynomial
of low degree in the Witt coordinates of that subtuple satisfies a jet condition.

After multiplication by a base-slot factor, each invariant derivative of low weight
has two representatives on the given jets. One has small degree relative to the size
of a label entry at the target. The other contains the corresponding large factor.

`SingleTargetGluing` reduces `NoSeed` to the impossibility of jet agreement
with positive degree gain and nonzero value at the target.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

def Seed (A D κ H c : ℝ) : Prop := Nonempty (SeedData A D κ H c)

end OAI.NumberTheory.EffectiveVojta.Jacobian
end
end


