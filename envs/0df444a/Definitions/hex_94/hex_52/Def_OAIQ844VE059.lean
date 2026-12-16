-- Prove2me | Definitions.hex_94.hex_52.Def_OAIQ844VE059
-- name    : OAIQ844VE059
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:06:03.512073+00:00
-- url     : https://prove2.me/theorems/945213cb-f8f5-533a-b40a-ec44dde3c431
-- title:
--   Definitions bundle OAIQ844VE059 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 190 declarations of OpenAI's Lean: 94 definitions, 2 instances and 94 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_388`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_228`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_241`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_247`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_248`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_301`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_306`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_307`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_310`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_311`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_312`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_316`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_321` and 54 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Vojta_Geometry_JetCounting_BoxComparison`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/BoxComparison.lean), [`Vojta_Geometry_JetCounting_MonomialCosts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/JetCounting/MonomialCosts.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031` and `OAIQ844VE032` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE085`, `OAIQ844VE087`, `OAIQ844VE088`, `OAIQ844VE089` and `OAIQ844VE090`.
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
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_MonomialCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic coefficient-cost API. -/

section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
variable {S S' : Finset R} {r s : ℝ} {x y : R}

instance instFiniteSubtypeMemSubmoduleCost : Module.Finite k (cost k S r) := by
  apply Module.Finite.iff_fg.mpr
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr]
    exact (Submodule.fg_span (S.finite_toSet.insert _)).pow _
  · rw [cost_eq_bot hr]; exact Submodule.fg_bot

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

theorem L_small (hx : 0 ≤ x) : 4 * L b x < x + 8 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 3 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem weak_growth (b : Bool) (x : ℝ) :
    (0 ≤ x → 4 ⋆ₗ L b x < x +ₗ (8 ⋆ₗ 1)) ∧
    (x ≤ 0 → 4 ⋆ₗ L b x < (-ₗ x) +ₗ (8 ⋆ₗ 1)) := by
  constructor <;> intro h
  · simpa [RealTerm.add, RealTerm.scale] using L_small (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using
      L_small (b := b) (neg_nonneg.mpr h)

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_BoxComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMvPolynomialMemSubmoduleSpace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient boxes and their slow dimension growth. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

variable {k}

variable {S : Finset R} {m n : ℕ}

lemma cost_le_box (r : ℝ) : cost k S r ≤ box k S ⌊r⌋₊ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr]; exact bot_le
  rw [cost_eq_pow hr]
  apply pow_le_pow_left'
  rw [Submodule.span_le]
  rintro x (rfl | hx)
  · exact Submodule.one_le.mp one_le_prod_pencil
  · have le : pencil k x ≤ ∏ y ∈ S, pencil k y :=
      Finset.single_le_prod' (fun _ _ => one_le_pencil _) hx
    exact le (Submodule.subset_span (by simp))

lemma box_le_cost : box k S n ≤ cost k S (S.card * (n : ℝ)) := by
  rw [cost_eq_pow (by positivity), ← Nat.cast_mul, Nat.floor_natCast, pow_mul]
  apply pow_le_pow_left'
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro x hx
  apply Submodule.span_mono
  exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr hx)

instance instFiniteSubtypeMemSubmoduleBox : Module.Finite k (box k S n) :=
  Submodule.finiteDimensional_of_le box_le_cost

lemma box_ratio_mul (hmn : m ≤ n) (V : Submodule k R) (hV : V.FG) :
    (finrank k ↥(box k S n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k ↥(box k S m * V) := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty =>
    unfold box
    rw [Finset.prod_empty, one_pow, one_pow, Finset.card_empty, pow_zero, one_mul, one_mul]
  | @insert x S hx ih =>
    have e (i : ℕ) :
        box k (insert x S) i * V = pencil k x ^ i * (box k S i * V) := by
      unfold box
      rw [Finset.prod_insert hx, mul_pow, mul_assoc]
    rw [e, e, Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
    have h : (box k S n).FG := Module.Finite.iff_fg.mp inferInstance
    apply (pencil_ratio x _ (h.mul hV) hmn).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_left_comm (pencil _ _ ^ _) (box k S n),
      mul_left_comm (pencil _ _ ^ _) (box k S m)]
    exact ih _ (((pencil_fg x).pow m).mul hV)

lemma box_ratio (hmn : m ≤ n) :
    (finrank k (box k S n) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k (box k S m) := by
  have h : (1 : Submodule k R).FG := by
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span (Set.finite_singleton _)
  have e := box_ratio_mul (S := S) hmn _ h
  rw [mul_one, mul_one] at e
  exact e

lemma cost_le_box_nat : cost k S n ≤ box k S n := by
  apply le_trans (cost_le_box _)
  rw [Nat.floor_natCast]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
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
theorem ec76064_1669_1_27 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

omit [Fintype I] in
theorem ec76064_1669_1_38 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec76064_1669_1_27 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_49 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_1669_1_15 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_51 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec76064_1669_1_15 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_1669_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec76064_1669_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_1669_1_26

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec76064_1669_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec76064_1669_1_26

omit [Fintype I] in
theorem ec76064_1669_1_69 :
    ∀ (L : Nat), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) L ec76064_1669_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast L) (@Nat.cast.{0} Real Real.instNatCast ec76064_1669_1_50)) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add L ec76064_1669_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_115 :
    Nat :=
  ec76064_1669_1_92 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_1669_1_116 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_66), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 s ec76064_1669_1_66 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8788) ec76064_1669_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_118 :
    Nat :=
  ec76064_1669_1_100 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_1669_1_123 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8788) ec76064_1669_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_125 :
    Nat :=
  ec76064_1669_1_105 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_1669_1_127 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8788) ec76064_1669_1_66

omit [Fintype I] in
theorem ec76064_1669_1_128 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_66) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8788) ec76064_1669_1_66 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8788) ec76064_1669_1_66

omit [Fintype I] in
theorem ec76064_1669_1_135 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec76064_1669_1_71

omit [Fintype I] in
theorem ec76064_1669_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_71), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 s ec76064_1669_1_71 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec76064_1669_1_71

omit [Fintype I] in
theorem ec76064_1669_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1669_1_66 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8788) ec76064_1669_1_66

omit [Fintype I] in
theorem ec76064_1669_1_142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec76064_1669_1_71

omit [Fintype I] in
theorem ec76064_1669_1_143 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_71) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec76064_1669_1_71 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec76064_1669_1_71

omit [Fintype I] in
theorem ec76064_1669_1_144 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_1669_1_71 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec76064_1669_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_147 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_1669_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_148 :
    Nat :=
  ec76064_1669_1_101 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_163 :
    Nat :=
  ec76064_1669_1_101 ec76064_1669_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_165 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_166 :
    Nat :=
  ec76064_1669_1_100 ec76064_1669_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_168 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1669_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_170 :
    Nat :=
  ec76064_1669_1_105 ec76064_1669_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_1669_1_53 ec76064_1669_1_26

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_192 :
    Nat :=
  ec76064_1669_1_92 ec76064_1669_1_23

omit [Fintype I] in
theorem ec76064_1669_1_198 :
    @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_1669_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit [Fintype I] in
theorem ec76064_1669_1_205 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_208 :
    Nat :=
  ec76064_1669_1_101 ec76064_1669_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_221 :
    Nat :=
  ec76064_1669_1_92 ec76064_1669_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_224 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_1669_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_228 :
    Nat :=
  ec76064_1669_1_100 ec76064_1669_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_231 :
    Nat :=
  Nat.mul (nat_lit 512) ec76064_1669_1_166

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_233 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1669_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_235 :
    Nat :=
  ec76064_1669_1_105 ec76064_1669_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_237 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_170

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_241 :
    Nat → Nat :=
  Nat.add ec76064_1669_1_237

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_247 :
    Nat :=
  Nat.mul (nat_lit 512) ec76064_1669_1_228

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_248 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1669_1_235

omit [Fintype I] in
theorem ec76064_1669_1_275 :
    ∀ (L : Nat) (y a b c : Real), @Eq.{1} Real (ec76064_1669_1_272 L) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) y) c :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_1669_1_272 L)

omit [Fintype I] in
theorem ec76064_1669_1_278 :
    ∀ (L : Nat) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec76064_1669_1_272 L)

omit [Fintype I] in
theorem ec76064_1669_1_281 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec76064_1669_1_271 B))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec76064_1669_1_271 B))) (ec76064_1669_1_271 B)) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec76064_1669_1_271 B)

omit [Fintype I] in
theorem ec76064_1669_1_284 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_272 L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_1669_1_272 L)

omit [Fintype I] in
theorem ec76064_1669_1_287 :
    ∀ (B : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec76064_1669_1_271 B)) :=
  fun (B : Real) ↦ (ec76064_1669_1_281 B).1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_301 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec76064_1669_1_289 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_304 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_1669_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_306 :
    Nat :=
  Nat.add ec76064_1669_1_148 ec76064_1669_1_224

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_307 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec76064_1669_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_310 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec76064_1669_1_291

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_311 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_1669_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_312 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_1669_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_313 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec76064_1669_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_315 :
    Nat :=
  Nat.add ec76064_1669_1_221 ec76064_1669_1_118

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_316 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 26) ec76064_1669_1_296

omit [Fintype I] in
theorem ec76064_1669_1_318 :
    ∀ (L : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_272 L) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_28 L) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_272 L) → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_28 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec76064_1669_1_272 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_28 L) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec76064_1669_1_272 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_28 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_272 L) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_28 L) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_272 L) → @LE.le.{0} Real Real.instLE (ec76064_1669_1_28 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_1669_1_272 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_28 L) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_1669_1_272 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_1669_1_28 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_272 L) → @LE.le.{0} Real Real.instLE (ec76064_1669_1_272 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_28 L) → @LE.le.{0} Real Real.instLE (ec76064_1669_1_28 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_272 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_28 L)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_272 L) (ec76064_1669_1_28 L))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_272 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_28 L)))))))))))))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec76064_1669_1_272 L) (ec76064_1669_1_28 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_321 :
    Nat :=
  Nat.add ec76064_1669_1_163 ec76064_1669_1_208

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_325 :
    Nat :=
  Nat.add ec76064_1669_1_192 ec76064_1669_1_228

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_331 :
    Nat :=
  Nat.add ec76064_1669_1_168 ec76064_1669_1_231

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_333 :
    Nat :=
  ec76064_1669_1_1 ec76064_1669_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_344 :
    Nat :=
  ec76064_1669_1_1 ec76064_1669_1_325

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_356 :
    Nat :=
  Nat.add ec76064_1669_1_233 ec76064_1669_1_247

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_361 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_58 L) ec76064_1669_1_312

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_365 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_1669_1_355 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_368 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_330 L ec76064_1669_1_52

omit [Fintype I] in
theorem ec76064_1669_1_374 :
    ∀ (L : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_368 L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec76064_1669_1_368 L) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec76064_1669_1_368 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_376 :
    Real :=
  ec76064_1669_1_147 ec76064_1669_1_316

omit [Fintype I] in
theorem ec76064_1669_1_391 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_380 L) (ec76064_1669_1_380 L) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_1669_1_380 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_399 :
    Nat :=
  Nat.add ec76064_1669_1_321 ec76064_1669_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_408 :
    Nat :=
  Nat.add ec76064_1669_1_306 ec76064_1669_1_235

omit [Fintype I] in
theorem ec76064_1669_1_435 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_430 L) (ec76064_1669_1_430 L) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_1669_1_430 L)

omit [Fintype I] in
theorem ec76064_1669_1_463 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_448 L) (ec76064_1669_1_448 L) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_1669_1_448 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_485 :
    Nat :=
  Nat.add ec76064_1669_1_248 ec76064_1669_1_399

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_486 :
    Nat :=
  ec76064_1669_1_241 ec76064_1669_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_586 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_397 L (ec76064_1669_1_368 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_622 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_430 L) (ec76064_1669_1_380 L)

omit [Fintype I] in
theorem ec76064_1669_1_1054 :
    ∀ (L : Nat) (B : Real), Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_632 L) :=
  fun (L : Nat) (B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_629 L) (ec76064_1669_1_632 L) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_286 B) (ec76064_1669_1_629 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_286 B) (ec76064_1669_1_287 B)) (ec76064_1669_1_1053 L B h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_1669_1_629 L) (ec76064_1669_1_632 L) (ec76064_1669_1_593 L))

omit [Fintype I] in
theorem ec76064_1669_1_1055 :
    ∀ (L : Nat) (B : Real), Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_28 L) :=
  fun (L : Nat) (B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_1669_1_28 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_1669_1_28 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_1669_1_295 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec76064_1669_1_244 L).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules L).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_1669_1_295 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_1669_1_295 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_1669_1_636 L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec76064_1669_1_492 L) (ec76064_1669_1_295 L)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_497 L) (ec76064_1669_1_492 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec76064_1669_1_484 L)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_1669_1_497 L) (ec76064_1669_1_492 L) (ec76064_1669_1_418 L)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_637 L) (ec76064_1669_1_636 L) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_1669_1_632 L) (ec76064_1669_1_637 L) (ec76064_1669_1_1054 L B h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_1669_1_632 L) (ec76064_1669_1_637 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec76064_1669_1_299 L) (ec76064_1669_1_497 L) (ec76064_1669_1_492 L) (ec76064_1669_1_632 L) (ec76064_1669_1_637 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_1669_1_345 L (ec76064_1669_1_497 L)) (ec76064_1669_1_632 L) (ec76064_1669_1_663 L) (ec76064_1669_1_303 L (ec76064_1669_1_497 L) (ec76064_1669_1_392 L) (ec76064_1669_1_588 L) (ec76064_1669_1_663 L) (ec76064_1669_1_302 L) (ec76064_1669_1_506 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec76064_1669_1_497 L) (ec76064_1669_1_392 L) ec76064_1669_1_52 (ec76064_1669_1_392 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec76064_1669_1_392 L)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_1669_1_497 L) (ec76064_1669_1_299 L) (ec76064_1669_1_588 L) (ec76064_1669_1_392 L) (ec76064_1669_1_663 L) (ec76064_1669_1_506 L) (ec76064_1669_1_302 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec76064_1669_1_497 L) ec76064_1669_1_52 (ec76064_1669_1_392 L) (ec76064_1669_1_392 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec76064_1669_1_392 L))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_1669_1_637 L)) (ec76064_1669_1_418 L)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec76064_1669_1_637 L) (ec76064_1669_1_636 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec76064_1669_1_492 L) (ec76064_1669_1_299 L) (ec76064_1669_1_295 L) (ec76064_1669_1_637 L) (ec76064_1669_1_636 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_1669_1_572 L (ec76064_1669_1_299 L)) (ec76064_1669_1_637 L) (ec76064_1669_1_662 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_1669_1_492 L) (ec76064_1669_1_299 L) (ec76064_1669_1_587 L) (ec76064_1669_1_392 L) (ec76064_1669_1_662 L) (ec76064_1669_1_510 L) (ec76064_1669_1_302 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec76064_1669_1_299 L) (ec76064_1669_1_587 L) ec76064_1669_1_52 (ec76064_1669_1_587 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec76064_1669_1_587 L)))) (ec76064_1669_1_303 L (ec76064_1669_1_492 L) (ec76064_1669_1_392 L) (ec76064_1669_1_587 L) (ec76064_1669_1_662 L) (ec76064_1669_1_302 L) (ec76064_1669_1_510 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec76064_1669_1_299 L) ec76064_1669_1_52 (ec76064_1669_1_587 L) (ec76064_1669_1_587 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec76064_1669_1_587 L))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_1669_1_636 L)) (ec76064_1669_1_76 L)))))))

omit [Fintype I] in
theorem ec76064_1669_1_1056 :
    ∀ (L : Nat) (B : Real), Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast L) :=
  fun (L : Nat) (B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules L).2 (ec76064_1669_1_1055 L B h)

omit [Fintype I] in
theorem ec76064_1669_1_1057 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_28 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (L : Nat) (B : Real) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec76064_1669_1_28 L) B hL (ec76064_1669_1_1055 L B h)

omit [Fintype I] in
theorem ec76064_1803_1_48 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_70 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec76064_1803_1_13 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_290 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec76064_1803_1_161 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_387 :
    @LE.le.{0} Real Real.instLE ec76064_1803_1_188 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76064_1803_1_188 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit [Fintype I] in
theorem ec76064_1803_1_395 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1803_1_79)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_1803_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (B : Real) ↦ (ec76064_1803_1_382 B).2.1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_569 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec76064_1803_1_550 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_570 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec76064_1803_1_550 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_574 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec76064_1803_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_577 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17) ec76064_1803_1_562

omit [Fintype I] in
theorem ec76064_1803_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec76064_1803_1_196 ec76064_1803_1_227) ec76064_1803_1_227 Bool.false (nat_lit 2) (nat_lit 1) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec76064_1803_1_196 ec76064_1803_1_227 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_584 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec76064_1803_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_585 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 63) ec76064_1803_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_663 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_1803_1_636

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_688 :
    Real :=
  ec76064_1803_1_234 ec76064_1803_1_574

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_747 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec76064_1803_1_736 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_894 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (ec76064_1803_1_525 B) (ec76064_1803_1_567 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec76064_1803_1_567 B) (ec76064_1803_1_525 B) (ec76064_1803_1_548 B)

omit [Fintype I] in
theorem ec76064_1803_1_956 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_595) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1803_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false ec76064_1803_1_595 ec76064_1803_1_227 Bool.false (nat_lit 2) (nat_lit 1) ec76064_1803_1_583 (@Eq.refl.{1} Bool Bool.true)).1 ec76064_1803_1_278

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1368 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_747 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1395 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_290 I ec_h0

omit [Fintype I] in
theorem ec76064_2162_1_1 :
    ∀ (b y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true b) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true b) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_93 :
    Real → Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_78 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_91

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_120 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec76064_2162_1_15 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_124 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_2162_1_15 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_136 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_2162_1_15 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec76064_2162_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_2162_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec76064_2162_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_2162_1_91

omit [Fintype I] in
theorem ec76064_2162_1_199 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec76064_2162_1_150 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec76064_2162_1_150 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_417 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88

omit [Fintype I] in
theorem ec76064_2162_1_442 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
theorem ec76064_2162_1_605 :
    ∀ (K : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_579 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_579 K)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_579 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_579 K))) (And (@LT.lt.{0} Real Real.instLT (ec76064_2162_1_579 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_579 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_579 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_579 K))) (@LE.le.{0} Real Real.instLE (ec76064_2162_1_579 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_579 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76064_2162_1_579 K)

omit [Fintype I] in
theorem ec76064_2162_1_615 :
    ∀ (K : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_580 K)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_580 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K))) (And (@LT.lt.{0} Real Real.instLT (ec76064_2162_1_580 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_580 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K))) (@LE.le.{0} Real Real.instLE (ec76064_2162_1_580 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76064_2162_1_580 K)

omit [Fintype I] in
theorem ec76064_2162_1_619 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_580 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K))) (And (@LT.lt.{0} Real Real.instLT (ec76064_2162_1_580 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_580 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K))) (@LE.le.{0} Real Real.instLE (ec76064_2162_1_580 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (K : Real) ↦ (ec76064_2162_1_615 K).2

omit [Fintype I] in
theorem ec76064_2162_1_620 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_579 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_579 K))) :=
  fun (K : Real) ↦ (ec76064_2162_1_605 K).1

omit [Fintype I] in
theorem ec76064_2162_1_621 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_580 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_580 K))) :=
  fun (K : Real) ↦ (ec76064_2162_1_615 K).1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_623 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_613 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_636 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_612 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_672 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec76064_2162_1_640

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_676 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_2162_1_634

omit [Fintype I] in
theorem ec76064_2162_1_734 :
    @LE.le.{0} Real Real.instLE ec76064_2162_1_634 ec76064_2162_1_91 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_2162_1_91 ec76064_2162_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_779 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_2162_1_579 K)) :=
  fun (K : Real) ↦ (ec76064_2162_1_605 K).2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules K ec76064_2162_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1

omit [Fintype I] in
theorem ec76064_2162_1_783 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec76064_2162_1_634) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec76064_2162_1_150)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_2162_1_634 ec76064_2162_1_150 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_802 :
    Real :=
  ec76064_2162_1_515 ec76064_2162_1_596

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_848 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec76064_2162_1_819

omit [Fintype I] in
theorem ec76064_2162_1_872 :
    ∀ (K b : Real), And (@LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_795 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_795 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_795 K) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_795 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true b) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_795 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_795 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true b) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_795 K)))))))) :=
  fun (K b : Real) ↦ (ec76064_2162_1_1 b (ec76064_2162_1_795 K)).2.2.2.2.2.2

omit [Fintype I] in
theorem ec76064_2162_1_920 :
    ∀ (K b : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b))) (And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_899 K b) (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_899 K b)) (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_899 K b) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b)) (ec76064_2162_1_899 K b)) (And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_899 K b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_899 K b))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_899 K b))))))) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (ec76064_2162_1_899 K b)

omit [Fintype I] in
theorem ec76064_2162_1_927 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_135 ec76064_2162_1_596 (nat_lit 2) :=
  @ec76064_2162_1_210 ec76064_2162_1_596 (nat_lit 2) ec76064_2162_1_548

omit [Fintype I] in
theorem ec76064_2162_1_930 :
    ∀ (K b : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_899 K b) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b)) (ec76064_2162_1_899 K b)) (And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_899 K b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_899 K b))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_899 K b)))) :=
  fun (K b : Real) ↦ (ec76064_2162_1_920 K b).2.2.2

omit [Fintype I] in
theorem ec76064_2162_1_1184 :
    @LE.le.{0} Real Real.instLE ec76064_2162_1_150 ec76064_2162_1_634 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_2162_1_634 ec76064_2162_1_150 ec76064_2162_1_783

omit [Fintype I] in
theorem ec76064_2162_1_1253 :
    ∀ (K b : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec76064_2162_1_596 (ec76064_2162_1_932 K b)) (ec76064_2162_1_932 K b) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec76064_2162_1_596 (ec76064_2162_1_932 K b) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

omit [Fintype I] in
theorem ec76064_2162_1_1361 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_2162_1_803 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec76064_2162_1_631 K))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_2162_1_803 K) (ec76064_2162_1_631 K) Bool.false (nat_lit 1) (nat_lit 0) (ec76064_2162_1_199 (ec76064_2162_1_631 K) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] in
theorem ec76064_2162_1_1365 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_2162_1_800 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec76064_2162_1_629 K))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_2162_1_800 K) (ec76064_2162_1_629 K) Bool.false (nat_lit 1) (nat_lit 0) (ec76064_2162_1_199 (ec76064_2162_1_629 K) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] in
theorem ec76064_2162_1_1390 :
    ∀ (f : Real → Real), @Eq.{1} Real ec76064_2162_1_802 ec76064_2162_1_1180 → @Eq.{1} Real (f ec76064_2162_1_802) (f ec76064_2162_1_1180) :=
  @ec76064_2162_1_17 ec76064_2162_1_802 ec76064_2162_1_1180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1414 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1275 K b R ec76064_2162_1_802

omit [Fintype I] in
theorem ec76064_2162_1_1431 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec76064_2162_1_152 ec76064_2162_1_596 :=
  @Mathlib.Meta.NormNum.isNat_lt_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (@FloorSemiring.instCharZero.{0} Real ec76064_2162_1_57 Real.partialOrder ec76064_2162_1_112) ec76064_2162_1_152 ec76064_2162_1_596 (nat_lit 0) (nat_lit 2) ec76064_2162_1_645 ec76064_2162_1_927 (@Eq.refl.{1} Bool Bool.false)

omit [Fintype I] in
theorem ec76064_2162_1_1457 :
    @LE.le.{0} Real Real.instLE ec76064_2162_1_150 ec76064_2162_1_91 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec76064_2162_1_150 ec76064_2162_1_634 ec76064_2162_1_91 ec76064_2162_1_1184 ec76064_2162_1_734

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1521 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_750 (ec76064_2162_1_1414 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1548 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_629 K) (ec76064_2162_1_800 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec76064_2162_1_800 K) (ec76064_2162_1_629 K) (ec76064_2162_1_1365 K)

omit [Fintype I] in
theorem ec76064_2162_1_1550 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_803 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_631 K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec76064_2162_1_803 K) (ec76064_2162_1_631 K) (ec76064_2162_1_1361 K)

omit [Fintype I] in
theorem ec76064_2162_1_1552 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_800 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_629 K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec76064_2162_1_800 K) (ec76064_2162_1_629 K) (ec76064_2162_1_1365 K)

omit [Fintype I] in
theorem ec76064_2162_1_1806 :
    @Eq.{1} Real ec76064_2162_1_802 (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110)))) ec76064_2162_1_608 ec76064_2162_1_658) :=
  @ec76064_2162_1_267 ec76064_2162_1_802 ec76064_2162_1_608 ec76064_2162_1_658 (@ec76064_2162_1_209 ec76064_2162_1_150 ec76064_2162_1_596 (nat_lit 1) (nat_lit 2) (@ec76064_2162_1_609 ec76064_2162_1_150 (ec76064_2162_1_553 ec76064_2162_1_596) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 2) (nat_lit 1) ec76064_2162_1_513 (@ec76064_2162_1_265 ec76064_2162_1_150 (nat_lit 1) ec76064_2162_1_635) (@ec76064_2162_1_543 ec76064_2162_1_596 (nat_lit 1) (nat_lit 1) (@ec76064_2162_1_265 ec76064_2162_1_596 (nat_lit 2) ec76064_2162_1_927)) ec76064_2162_1_123 ec76064_2162_1_60)) ec76064_2162_1_511 ec76064_2162_1_690

omit [Fintype I] in
theorem ec76064_3062_1_289 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
theorem ec76064_3062_1_385 :
    ∀ (K : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_3062_1_360 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_360 K)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_360 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_3062_1_360 K))) (And (@LT.lt.{0} Real Real.instLT (ec76064_3062_1_360 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec76064_3062_1_360 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_360 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_3062_1_360 K))) (@LE.le.{0} Real Real.instLE (ec76064_3062_1_360 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec76064_3062_1_360 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76064_3062_1_360 K)

omit [Fintype I] in
theorem ec76064_3062_1_387 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_3062_1_360 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_360 K))) :=
  fun (K : Real) ↦ (ec76064_3062_1_385 K).1

omit [Fintype I] in
theorem ec76064_3062_1_415 :
    ∀ (m : Nat) (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_397 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LT.lt.{0} Real Real.instLT (ec76064_3062_1_397 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_397 K) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec76064_3062_1_397 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_397 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE (ec76064_3062_1_397 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_397 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_3062_1_397 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_3062_1_397 K) → @LE.le.{0} Real Real.instLE (ec76064_3062_1_397 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_397 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_397 K)))))))))))))) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_397 K)

omit [Fintype I] in
theorem ec76064_3062_1_436 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec76064_3062_1_373 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec76064_3062_1_373 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

omit [Fintype I] in
theorem ec76064_3062_1_741 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_3062_1_481 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec76064_3062_1_397 K))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_3062_1_481 K) (ec76064_3062_1_397 K) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec76064_3062_1_123 (ec76064_3062_1_397 K) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] in
theorem ec76064_3062_1_826 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_481 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_397 K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec76064_3062_1_481 K) (ec76064_3062_1_397 K) (ec76064_3062_1_741 K)

omit [Fintype I] in
theorem ec76064_3062_1_966 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_531 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_454 m K)) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec76064_3062_1_531 m K) (ec76064_3062_1_454 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_481 K) (ec76064_3062_1_397 K) (ec76064_3062_1_531 m K) (ec76064_3062_1_454 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_3062_1_203 m (ec76064_3062_1_481 K)) (ec76064_3062_1_531 m K) (ec76064_3062_1_619 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_481 K) (ec76064_3062_1_330 m) (ec76064_3062_1_568 K) (ec76064_3062_1_619 m K) (ec76064_3062_1_29 m) (ec76064_3062_1_491 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_123 (ec76064_3062_1_568 K) (ec76064_3062_1_568 K) (ec76064_3062_1_573 K))) (ec76064_3062_1_489 K (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_568 K) (ec76064_3062_1_330 m) (ec76064_3062_1_619 m K) (ec76064_3062_1_491 K) (ec76064_3062_1_29 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_568 K) ec76064_3062_1_123 (ec76064_3062_1_568 K) (ec76064_3062_1_570 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec76064_3062_1_454 m K)) (ec76064_3062_1_741 K))

omit [Fintype I] in
theorem ec76064_4235_1_67 :
    ∀ (L : Nat) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_4235_1_34 L)

omit [Fintype I] in
theorem ec76064_4235_1_80 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec76064_4235_1_68 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec76064_4235_1_68 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec76064_4235_1_68

omit [Fintype I] in
theorem ec76064_4235_1_91 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B) :=
  fun (L : Nat) (B : Real) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec76064_4235_1_34 L) B hL

omit [Fintype I] in
theorem ec76064_4235_1_106 :
    ∀ (L : Nat) (H : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))))))))) :=
  fun (L : Nat) (H : Real) ↦ (ec76064_4235_1_67 L H).2.2.2.2

omit [Fintype I] in
theorem ec76064_4235_1_108 :
    ∀ (L : Nat) (H : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H)))))))) :=
  fun (L : Nat) (H : Real) ↦ (ec76064_4235_1_106 L H).2

omit [Fintype I] in
theorem ec76064_4235_1_109 :
    ∀ (L : Nat) (H : Real), And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))))))) :=
  fun (L : Nat) (H : Real) ↦ (ec76064_4235_1_108 L H).2

omit [Fintype I] in
theorem ec76064_4235_1_164 :
    ∀ (K : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_4235_1_145 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_145 K)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_145 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_4235_1_145 K))) (And (@LT.lt.{0} Real Real.instLT (ec76064_4235_1_145 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec76064_4235_1_145 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_145 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec76064_4235_1_145 K))) (@LE.le.{0} Real Real.instLE (ec76064_4235_1_145 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec76064_4235_1_145 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76064_4235_1_145 K)

omit [Fintype I] in
theorem ec76064_4235_1_170 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec76064_4235_1_145 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_145 K))) :=
  fun (K : Real) ↦ (ec76064_4235_1_164 K).1

omit [Fintype I] in
theorem ec76064_4235_1_329 :
    ∀ (L : Nat) (H K : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_121 L H) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_263 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_263 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_263 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_121 L H) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_263 K) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_263 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_121 L H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_263 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_121 L H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_263 K))))))))) :=
  fun (L : Nat) (H K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)).2.2.2.2.2

omit [Fintype I] in
theorem ec76064_4235_1_330 :
    ∀ (L : Nat) (H K : Real), And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_263 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_263 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_121 L H) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_263 K) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_263 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_121 L H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_263 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_121 L H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_263 K)))))))) :=
  fun (L : Nat) (H K : Real) ↦ (ec76064_4235_1_329 L H K).2

omit [Fintype I] in
theorem ec76064_4235_1_400 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec76064_4235_1_252 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec76064_4235_1_179 K))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_4235_1_252 K) (ec76064_4235_1_179 K) Bool.false (nat_lit 1) (nat_lit 0) (ec76064_4235_1_80 (ec76064_4235_1_179 K) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] in
theorem ec76064_4235_1_431 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_252 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_179 K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec76064_4235_1_252 K) (ec76064_4235_1_179 K) (ec76064_4235_1_400 K)

omit [Fintype I] in
theorem ec76064_4235_1_665 :
    ∀ (L : Nat) (H : Real), And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_34 L) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_34 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_34 L) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_34 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))))))) :=
  fun (L : Nat) (H : Real) ↦ ec76064_4235_1_109 L H

omit [Fintype I] in
theorem ec76064_4235_1_667 :
    ∀ (L : Nat) (H K : Real), And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_263 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_263 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_121 L H) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_121 L H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_4235_1_263 K) → @LE.le.{0} Real Real.instLE (ec76064_4235_1_263 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_121 L H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_263 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_121 L H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_4235_1_263 K)))))))) :=
  fun (L : Nat) (H K : Real) ↦ ec76064_4235_1_330 L H K

omit [Fintype I] in
theorem ec76064_4235_1_680 :
    ∀ (L : Nat) (H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_664 L H) :=
  fun (L : Nat) (H K : Real) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_4235_1_664 L H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_664 L H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_4235_1_666 L H K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_664 L H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_263 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_666 L H K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_4235_1_667 L H K).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_263 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_4235_1_263 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_263 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_4235_1_666 L H K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec76064_4235_1_329 L H K).1 ((ec76064_4235_1_106 L H).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules L).1 hh)) (ec76064_4235_1_679 L H K h))))) (ec76064_4235_1_679 L H K h))

omit [Fintype I] in
theorem ec76064_4235_1_681 :
    ∀ (L : Nat) (H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_34 L) :=
  fun (L : Nat) (H K : Real) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K))) ↦ ec76064_4235_1_64 L (ec76064_4235_1_82 L (ec76064_4235_1_664 L H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_78 L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_4235_1_664 L H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_4235_1_665 L H).1 hh) (ec76064_4235_1_680 L H K hh h))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

theorem ec70422_944_1_11 :
    ∀ (x : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec70422_944_1_7 x))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70422_944_1_7 x))) (ec70422_944_1_7 x)) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec70422_944_1_7 x)

@[reducible] noncomputable def ec70422_944_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14) ec70422_944_1_105

@[reducible] noncomputable def ec70422_944_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_944_1_38 ec70422_944_1_110

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem ec70422_1120_1_113 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec70422_1120_1_77 n) ec70422_1120_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec70422_1120_1_77 n)) (@Nat.cast.{0} Real Real.instNatCast ec70422_1120_1_28)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec70422_1120_1_77 n) ec70422_1120_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_388 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


