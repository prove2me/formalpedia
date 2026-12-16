-- Prove2me | Definitions.hex_ae.hex_ab.Def_OAIQ844VE032
-- name    : OAIQ844VE032
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:51:40.397716+00:00
-- url     : https://prove2.me/theorems/aeabfde1-b621-5c9d-9ded-cf8c089c99f5
-- title:
--   Definitions bundle OAIQ844VE032 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 979 declarations of OpenAI's Lean: 763 definitions, 1 instance and 215 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_279`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_302`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_346`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_347`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_375`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_404`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_406`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_416`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_462`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_464`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_489`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_508`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_546`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_586`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_632`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_659`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_663`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_723`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_740`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_742`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_763`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_775`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_793`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_887`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_893`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_895`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_896`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_902`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_903` and 723 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Jacobian_AugmentedDiscrepancy`, `EffectiveVojta_Jacobian_ChartBound`, `EffectiveVojta_Jacobian_ChartCertificate`, `EffectiveVojta_Jacobian_ChartComplexity`, `EffectiveVojta_Jacobian_ClearedDegree`, `EffectiveVojta_Jacobian_DerivativeIdealIdentity`, `EffectiveVojta_Jacobian_IntegerEstimate`, `EffectiveVojta_Jacobian_TargetDigits`, `EffectiveVojta_Jacobian_WittLengthThreshold`, `Transcendence_Arith_Scl_Rules`, `Vojta_Geometry_JetCounting_CoefficientSpaces`, `Vojta_Geometry_WittDifferential`, `Vojta_Geometry_WittTransition_ChartModels`, `Vojta_Geometry_WittTransition_RationalChart`, `Vojta_Geometry_WittTransition_UnipotentSubstitution`, `Vojta_Geometry_WittTransition_UniversalIdentity`.
--
--   **Imports.** It imports the bundles `OAIQ844VE000`, `OAIQ844VE002`, `OAIQ844VE003`, `OAIQ844VE006`, `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE009` and `OAIQ844VE010` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE059`, `OAIQ844VE060`, `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE069`, `OAIQ844VE070`, `OAIQ844VE071` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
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
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
import Definitions.hex_7f.hex_3a.Def_OAIQ844VE003
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_fc.hex_0e.Def_OAIQ844VE009
import Definitions.hex_69.hex_ad.Def_OAIQ844VE010

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AugmentedDiscrepancy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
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

/-- The base slot raised to `lastWeight p s`. -/
def basePower (p s : ℕ) [NeZero s] (i : ι) : WP ι s (ZMod p) := X (i, 0) ^ lastWeight p s

/-- Image of the label under the integer map, the center used for jets. -/
def center (p s : ℕ) [Fact p.Prime] (z : ι → ℤ) (i : ι) : W p s (ZMod p) := z i

/-! ## Sizes and scales -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ClearedDegree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degree of cleared Jacobian entries -/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial

variable {I R : Type*} [CommRing R]

lemma degree_clearedEntry (Z N : MvPolynomial I R) (j) :
    (Z * pderiv j N - N * pderiv j Z).totalDegree ≤ Z.totalDegree + N.totalDegree := by
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  · exact (totalDegree_mul ..).trans (Nat.add_le_add_left (degree_pderiv ..) _)
  · rw [Nat.add_comm]
    exact (totalDegree_mul ..).trans (Nat.add_le_add_left (degree_pderiv ..) _)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem pow (x : ℝ) (k n d : Nat) (h : Scale x 1 false n d) :
    Scale (x ^ k) 1 false (n ^ k) (d ^ k) := by
  unfold Scale at *
  rw [h]
  simp [sgn, div_pow]

theorem mul (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x * y) 1 (s != t) (n * p) (d * q) := by
  unfold Scale at *
  rw [h, g]
  cases s <;> cases t <;> simp [sgn, div_mul_div_comm]

def Priced (b : Bool) (m n : Nat) (l : ℝ) :=
  0 < (m : ℝ) ∧ 0 < (n : ℝ) ∧ K b m n = l

theorem charge (b : Bool) (m n : Nat) (p : ((1 : Nat).ble m && (1 : Nat).ble n) = true) :
    Priced b m n (K b m n) := ⟨(pos p).1, (pos p).2, rfl⟩

end Scale

section Natural
variable (m n : ℕ)

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) +ₗ 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
end Natural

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ChartModels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading the coefficient list

We plan to apply `ImplicitWittTransition` to rational coordinate changes, using the coefficient
field `Frac ((ZMod p)[x])`, with an appropriate finite set of cost generators. Here we
prepare those generators (including the entries for a Gaussian reduction). We need
uniformity of constants as p grows, so work first with fractions over the integers,
specializing all data at large p.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section chart
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

lemma det_jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    (jac Z N f q).det = q ^ (2 * Fintype.card I) * f (clearedJacobian Z N) := by
  rw [clearedJacobian, f.map_det, pow_mul, ← Matrix.det_smul]
  congr 1

/-- Small rational chart data at base f. -/
@[expose] def GoodChart
    (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (f : MvPolynomial I ℤ →+* R) (G : Finset R) (b : ℝ) (l : ℕ) : Prop :=
  ∃ q : R, f Z * q = 1 ∧ q ∈ cost k G b ∧
    (∀ i, f (X i) ∈ cost k G b) ∧
    (∀ i, f (N i) * q ∈ cost k G b) ∧
    (∀ i j, jac Z N f q i j ∈ cost k G b) ∧
    (∃ B, jac Z N f q * B = 1 ∧ ∀ i j, B i j ∈ cost k G b) ∧
    ∃ ls : List (Matrix I I R), ls.length = l ∧ ls.prod = jac Z N f q ∧
      ∀ A ∈ ls, SmallMatrix k G b A

end chart

open Filter

open scoped nonZeroDivisors

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

lemma square_le_generatorBound (n : ℕ) : (n + 1) ^ 2 ≤ generatorBound n := by
  unfold generatorBound
  exact (Nat.pow_le_pow_right (by omega) (show 2 ≤ 3 by decide)).trans (by omega)

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_CoefficientSpaces
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Linear algebra for approximate-invariance path gluing and coefficient spaces. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

section Spaces
open MvPolynomial
variable {σ : Type} (s : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → Submodule k R)

def coeffsEquiv : (space s b) ≃ₗ[k] (∀ e : s, b e) :=
  LinearEquiv.ofBijective (coeffsL s b) (by
    classical
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro f h
      apply Subtype.ext
      apply MvPolynomial.ext
      intro e
      change _ = 0
      by_contra he
      exact he (congrArg Subtype.val (congrFun h ⟨e, f.prop.1 (mem_support_iff.mpr he)⟩))
    · intro z
      let Z (e) := if h : e ∈ s then (z ⟨e, h⟩).val else 0
      let f := ∑ e ∈ s, monomial e (Z e)
      have hf (e) : f.coeff e = Z e := by
        rw [coeff_sum, Finset.sum_eq_single e]
        · rw [coeff_monomial, ite_eq_left rfl]
        · intro y _ hy
          rw [coeff_monomial, ite_eq_right hy]
        · intro h
          rw [coeff_monomial, ite_eq_left rfl]
          exact dite_eq_right h
      refine ⟨⟨f, ?_⟩, ?_⟩
      · constructor
        · intro e he
          by_contra h
          exact mem_support_iff.mp he ((hf e).trans (dite_eq_right h))
        · intro e
          rw [hf]
          unfold Z
          split
          · exact (z ⟨e, ‹_›⟩).prop
          · exact (b e).zero_mem
      · exact funext fun e => Subtype.ext ((hf e.val).trans (dite_eq_left e.prop)))

instance instFiniteSubtypeMvPolynomialMemSubmoduleSpace [∀ e, Module.Finite k (b e)] : Module.Finite k (space s b) :=
  Module.Finite.equiv (coeffsEquiv s b).symm

lemma finrank_space [∀ e, Module.Finite k (b e)] :
    finrank k (space s b) = ∑ e ∈ s, finrank k (b e) := by
  rw [(coeffsEquiv s b).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_attach s (fun e => finrank k (b e))

end Spaces

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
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
@[reducible] noncomputable def ec76064_1669_1_59 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_1669_1_28 L)

omit [Fintype I] in
theorem ec76064_1669_1_76 :
    ∀ (L : Nat), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) L ec76064_1669_1_32)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast L) ec76064_1669_1_32) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow L ec76064_1669_1_32

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 67108864) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec76064_1669_1_52

omit [Fintype I] in
theorem ec76064_1669_1_196 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1669_1_46)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1669_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_1669_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1669_1_46) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false B ec76064_1669_1_46 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec76064_1669_1_203 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_1669_1_204 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1669_1_46)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_1669_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (B : Real) ↦ (ec76064_1669_1_196 B).2.1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_216 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_28 L) ec76064_1669_1_109

omit [Fintype I] in
theorem ec76064_1669_1_244 :
    ∀ (L : Nat), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec76064_1669_1_28 L) ec76064_1669_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_1669_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec76064_1669_1_28 L)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_1669_1_28 L) → @LE.le.{0} Real Real.instLE (ec76064_1669_1_28 L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec76064_1669_1_28 L) ec76064_1669_1_32) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) :=
  fun (L : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec76064_1669_1_28 L) ec76064_1669_1_32 (@Eq.refl.{1} Bool Bool.true)).2.2

omit [Fintype I] in
theorem ec76064_1669_1_302 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_299 L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_299 L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_1669_1_299 L)

omit [Fintype I] in
theorem ec76064_1669_1_303 :
    ∀ (L : Nat) (y a b c : Real), @Eq.{1} Real (ec76064_1669_1_299 L) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_299 L) y) c :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_1669_1_299 L)

omit [Fintype I] in
theorem ec76064_1669_1_317 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec76064_1669_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec76064_1669_1_52)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_1669_1_109 ec76064_1669_1_52 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec76064_1669_1_50)

omit [Fintype I] in
theorem ec76064_1669_1_337 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec76064_1669_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec76064_1669_1_276 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_345 :
    Nat → Real → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_77 (ec76064_1669_1_299 L)

omit [Fintype I] in
theorem ec76064_1669_1_351 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_346 L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_346 L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_1669_1_346 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_392 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_345 L ec76064_1669_1_52

omit [Fintype I] in
theorem ec76064_1669_1_418 :
    ∀ (L : Nat), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec76064_1669_1_226 L) (ec76064_1669_1_326 L))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1669_1_226 L)) (ec76064_1669_1_326 L)) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec76064_1669_1_226 L) (ec76064_1669_1_326 L)

omit [Fintype I] in
theorem ec76064_1669_1_421 :
    @LE.le.{0} Real Real.instLE ec76064_1669_1_52 ec76064_1669_1_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec76064_1669_1_109 ec76064_1669_1_52 ec76064_1669_1_317

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_429 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_397 L ec76064_1669_1_52

omit [Fintype I] in
theorem ec76064_1669_1_506 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_497 L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_497 L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_1669_1_497 L)

omit [Fintype I] in
theorem ec76064_1669_1_510 :
    ∀ (L : Nat), @Eq.{1} Real (ec76064_1669_1_492 L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_1669_1_492 L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_1669_1_492 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_572 :
    Nat → Real → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_77 (ec76064_1669_1_492 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_587 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_572 L ec76064_1669_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_588 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_573 L ec76064_1669_1_52

omit [Fintype I] in
theorem ec76064_1669_1_593 :
    ∀ (L : Nat), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec76064_1669_1_484 L) (ec76064_1669_1_270 L))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1669_1_484 L)) (@Nat.cast.{0} Real Real.instNatCast (ec76064_1669_1_270 L))) :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec76064_1669_1_484 L) (ec76064_1669_1_270 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_636 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_572 L (ec76064_1669_1_295 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_637 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_345 L (ec76064_1669_1_492 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_662 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_345 L (ec76064_1669_1_587 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_663 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_573 L (ec76064_1669_1_392 L)

omit [Fintype I] in
theorem ec76064_1669_1_1053 :
    ∀ (L : Nat) (B : Real), Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B)) → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_286 B) (ec76064_1669_1_629 L) :=
  fun (L : Nat) (B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec76064_1669_1_629 L) (ec76064_1669_1_286 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_1669_1_629 L) (ec76064_1669_1_286 B) h

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 21) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1525753) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 963) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 184467440737095516153) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 152576) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1926) ec76064_1803_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 49990631424) ec76064_1803_1_95

omit [Fintype I] in
theorem ec76064_1803_1_209 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec76064_1803_1_193 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec76064_1803_1_193 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec76064_1803_1_193

omit [Fintype I] in
theorem ec76064_1803_1_265 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec76064_1803_1_192 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec76064_1803_1_192 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec76064_1803_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_737 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec76064_1803_1_732 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1292 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_732 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1316 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_737 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_27 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) R

omit [Fintype I] in
theorem ec76064_2162_1_28 :
    ∀ (K : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 495616) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_218 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_221 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_227 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 409) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 495615) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_236 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 393) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_243 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 377) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_246 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add M ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_247 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_252 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add R ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_374 :
    Real → Real → Real :=
  @ec76064_2162_1_86 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)))

omit [Fintype I] in
theorem ec76064_2162_1_429 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_2162_1_111)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_2162_1_111)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_2162_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_2162_1_111) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (K : Real) ↦ (ec76064_2162_1_28 K ec76064_2162_1_111 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec76064_2162_1_438 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_443 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_2162_1_111)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_2162_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K)) :=
  fun (K : Real) ↦ (ec76064_2162_1_429 K).2.1

omit [Fintype I] in
theorem ec76064_2162_1_444 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_2162_1_138)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76064_2162_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K)) :=
  fun (K : Real) ↦ (ec76064_2162_1_28 K ec76064_2162_1_138 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_451 :
    Real → Real → Real :=
  @ec76064_2162_1_86 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec76064_2162_1_98))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_468 :
    Real → Real → Real :=
  @ec76064_2162_1_87 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec76064_2162_1_98))

omit [Fintype I] in
theorem ec76064_2162_1_513 :
    @Eq.{1} (Real → Real → Real) ec76064_2162_1_374 ec76064_2162_1_374 :=
  ec76064_2162_1_90 ec76064_2162_1_374

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_523 :
    Real → Real → Real :=
  @ec76064_2162_1_96 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec76064_2162_1_81))))

omit [Fintype I] in
theorem ec76064_2162_1_534 :
    ∀ (M a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) c) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec76064_2162_1_490 M)

omit [Fintype I] in
theorem ec76064_2162_1_535 :
    ∀ (M : Real), @Eq.{1} Real (ec76064_2162_1_490 M) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_2162_1_490 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_542 :
    Real → Nat → Real :=
  @ec76064_2162_1_97 (@ec76064_2162_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec76064_2162_1_9))))

omit [Fintype I] in
theorem ec76064_2162_1_548 :
    @Eq.{1} Real (@ec76064_2162_1_3 (@ec76064_2162_1_41 (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_135) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))) (@ec76064_2162_1_3 (@ec76064_2162_1_41 (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_135) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))) :=
  @Eq.refl.{1} Real (@ec76064_2162_1_3 (@ec76064_2162_1_41 (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_135) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0))))

omit [Fintype I] in
theorem ec76064_2162_1_551 :
    @Eq.{1} (Real → Real → Real) ec76064_2162_1_468 ec76064_2162_1_468 :=
  ec76064_2162_1_90 ec76064_2162_1_468

omit [Fintype I] in
theorem ec76064_2162_1_554 :
    @Eq.{1} (Real → Real → Real) ec76064_2162_1_451 ec76064_2162_1_451 :=
  ec76064_2162_1_90 ec76064_2162_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_564 :
    Real → Real → Real :=
  @ec76064_2162_1_86 (@instHMul.{0} Real ec76064_2162_1_361)

omit [Fintype I] in
theorem ec76064_2162_1_578 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec76064_2162_1_451 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec76064_2162_1_9)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_2162_1_9))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_2162_1_9))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_2162_1_9))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec76064_2162_1_9))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec76064_2162_1_9 ec76064_2162_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_584 :
    Real :=
  @ec76064_2162_1_63 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec76064_2162_1_437))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_590 :
    Real → Real → Real :=
  @ec76064_2162_1_96 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec76064_2162_1_185))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_606 :
    Real → Real → Real :=
  fun (R : Real) ↦ @ec76064_2162_1_86 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real ec76064_2162_1_183)))) R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_608 :
    Real :=
  @ec76064_2162_1_63 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec76064_2162_1_474))

omit [Fintype I] in
theorem ec76064_2162_1_609 :
    ∀ {a b : Real} {na nb nc da db dc k : Nat}, @Eq.{1} (Real → Real → Real) ec76064_2162_1_374 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec76064_2162_1_187)))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec76064_2162_1_187 a na da → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec76064_2162_1_187 b nb db → @Eq.{1} Nat (Nat.mul na nb) (Nat.mul k nc) → @Eq.{1} Nat (Nat.mul da db) (Nat.mul k dc) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec76064_2162_1_187 (ec76064_2162_1_374 a b) nc dc :=
  @Mathlib.Meta.NormNum.isNNRat_mul.{0} Real ec76064_2162_1_187 ec76064_2162_1_374

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_610 :
    Real → Real → Real :=
  @ec76064_2162_1_86 (@instHMul.{0} Real (@inferInstance.{1} (Mul.{0} Real) ec76064_2162_1_361))

omit [Fintype I] in
theorem ec76064_2162_1_635 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_135 ec76064_2162_1_150 (nat_lit 1) :=
  @ec76064_2162_1_210 ec76064_2162_1_150 (nat_lit 1) ec76064_2162_1_184

omit [Fintype I] in
theorem ec76064_2162_1_637 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec76064_2162_1_468 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec76064_2162_1_142))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 (ec76064_2162_1_468 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec76064_2162_1_142 ec76064_2162_1_468

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_641 :
    Real → Real → Real :=
  @ec76064_2162_1_96 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real (@NonUnitalNonAssocRing.toAddCommGroup.{0} Real ec76064_2162_1_183)))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_652 :
    Real :=
  @ec76064_2162_1_3 (@ec76064_2162_1_41 (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_437) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_658 :
    Real :=
  @ec76064_2162_1_3 (@ec76064_2162_1_41 (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_474) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_670 :
    Real → Real :=
  ec76064_2162_1_468 ec76064_2162_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_680 :
    Real → Real :=
  ec76064_2162_1_468 ec76064_2162_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_685 :
    Real → Real :=
  ec76064_2162_1_468 ec76064_2162_1_440

omit [Fintype I] in
theorem ec76064_2162_1_690 :
    @Eq.{1} Real ec76064_2162_1_658 ec76064_2162_1_658 :=
  @Eq.refl.{1} Real ec76064_2162_1_658

omit [Fintype I] in
theorem ec76064_2162_1_705 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_585) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec76064_2162_1_585 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_727 :
    Real → Real :=
  fun (M : Real) ↦ ec76064_2162_1_643 M ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_739 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_214 b (ec76064_2162_1_631 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_750 :
    Real → Real :=
  ec76064_2162_1_171 ec76064_2162_1_652

omit [Fintype I] in
theorem ec76064_2162_1_754 :
    ∀ {e1 e2 t1 t2 : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec76064_2162_1_132)))) ec76064_2162_1_652 e1) t1 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec76064_2162_1_132)))) ec76064_2162_1_652 e2) t2 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec76064_2162_1_132)))) ec76064_2162_1_652 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec76064_2162_1_132))))) e1 e2)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec76064_2162_1_132))))) t1 t2) :=
  @Mathlib.Tactic.CancelDenoms.sub_subst.{0} Real ec76064_2162_1_132 ec76064_2162_1_652

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_785 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_515 (ec76064_2162_1_580 K)

omit [Fintype I] in
theorem ec76064_2162_1_793 :
    ∀ {b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec76064_2162_1_468 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec76064_2162_1_142))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 ec76064_2162_1_440 a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 (ec76064_2162_1_468 ec76064_2162_1_440 b) c :=
  @ec76064_2162_1_637 ec76064_2162_1_440

omit [Fintype I] in
theorem ec76064_2162_1_798 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_135 ec76064_2162_1_584 (nat_lit 1) :=
  @ec76064_2162_1_210 ec76064_2162_1_584 (nat_lit 1) ec76064_2162_1_184

omit [Fintype I] in
theorem ec76064_2162_1_805 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_135 ec76064_2162_1_608 (nat_lit 1) :=
  @ec76064_2162_1_210 ec76064_2162_1_608 (nat_lit 1) ec76064_2162_1_184

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_813 :
    Real :=
  ec76064_2162_1_670 ec76064_2162_1_435

omit [Fintype I] in
theorem ec76064_2162_1_816 :
    ∀ (K : Real), @Eq.{1} Real (ec76064_2162_1_803 K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_803 K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_2162_1_803 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_825 :
    Real :=
  ec76064_2162_1_685 ec76064_2162_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_826 :
    Real → Real :=
  ec76064_2162_1_564 ec76064_2162_1_584

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_840 :
    Real :=
  ec76064_2162_1_685 ec76064_2162_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_849 :
    Real :=
  ec76064_2162_1_468 ec76064_2162_1_439 ec76064_2162_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_874 :
    Real → Real :=
  ec76064_2162_1_564 ec76064_2162_1_652

omit [Fintype I] in
theorem ec76064_2162_1_876 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec76064_2162_1_849) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec76064_2162_1_50 ec76064_2162_1_849

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_881 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_874 R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_882 :
    Real :=
  ec76064_2162_1_553 ec76064_2162_1_658

omit [Fintype I] in
theorem ec76064_2162_1_883 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_849 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec76064_2162_1_849 :=
  ec76064_2162_1_12 ec76064_2162_1_849

omit [Fintype I] in
theorem ec76064_2162_1_884 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_840 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec76064_2162_1_840 :=
  ec76064_2162_1_12 ec76064_2162_1_840

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_904 :
    Real → Real :=
  ec76064_2162_1_610 ec76064_2162_1_652

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_908 :
    Real → Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_451 (ec76064_2162_1_542 R ec76064_2162_1_441)

omit [Fintype I] in
theorem ec76064_2162_1_936 :
    ∀ (R : Real), @Eq.{1} Real (ec76064_2162_1_904 R) (ec76064_2162_1_904 R) :=
  fun (R : Real) ↦ @rfl.{1} Real (ec76064_2162_1_904 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_943 :
    Real :=
  ec76064_2162_1_874 ec76064_2162_1_150

omit [Fintype I] in
theorem ec76064_2162_1_974 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_135 ec76064_2162_1_652 (nat_lit 2) :=
  @ec76064_2162_1_210 ec76064_2162_1_652 (nat_lit 2) ec76064_2162_1_548

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_988 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_171 (ec76064_2162_1_803 K) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_992 :
    Real → Real → Real :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_2162_1_932 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1003 :
    ∀ (K : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec76064_2162_1_988 K)) (ec76064_2162_1_988 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec76064_2162_1_988 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1034 :
    Real → Real → Real → Real → Real :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1029 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1049 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_908 R ec76064_2162_1_337

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1052 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1034 K b R (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1064 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_908 R ec76064_2162_1_440

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1066 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_908 R ec76064_2162_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1068 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_182 (ec76064_2162_1_915 K b) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1080 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_2162_1_1053 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1090 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_214 b (ec76064_2162_1_988 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1106 :
    Real → Real → Prop :=
  fun (R : Real) ↦ @Eq.{1} Real (ec76064_2162_1_1066 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1107 :
    Real :=
  ec76064_2162_1_826 ec76064_2162_1_608

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1157 :
    Real :=
  @ec76064_2162_1_85 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real ec76064_2162_1_68))) ec76064_2162_1_652 ec76064_2162_1_658

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1180 :
    Real :=
  @ec76064_2162_1_85 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec76064_2162_1_211))) ec76064_2162_1_608 ec76064_2162_1_658

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1183 :
    Real → Real → Real → Real → Prop :=
  fun (K b R : Real) ↦ @Eq.{1} Real (ec76064_2162_1_1164 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1197 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec76064_2162_1_652 ec76064_2162_1_840 → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_840 b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_652 b) c :=
  @ec76064_2162_1_39 ec76064_2162_1_652 ec76064_2162_1_840

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1213 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_237 R (ec76064_2162_1_1068 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1227 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1034 K b R (ec76064_2162_1_491 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1230 :
    Real → Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_468 (ec76064_2162_1_1049 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1232 :
    Real → Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_468 (ec76064_2162_1_1064 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1261 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_182 (ec76064_2162_1_491 R) (ec76064_2162_1_1029 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1263 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_1255 K b R) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1255 K b R) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec76064_2162_1_1255 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1272 :
    @Eq.{1} Real ec76064_2162_1_652 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec76064_2162_1_19 ec76064_2162_1_652 (nat_lit 2) ec76064_2162_1_974

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1275 :
    Real → Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_523 (ec76064_2162_1_1164 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1311 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_468 (ec76064_2162_1_1066 R) ec76064_2162_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1317 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_1232 R ec76064_2162_1_435

omit [Fintype I] in
theorem ec76064_2162_1_1326 :
    ∀ (R : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1317 R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec76064_2162_1_1317 R) :=
  fun (R : Real) ↦ ec76064_2162_1_12 (ec76064_2162_1_1317 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1329 :
    Real → Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_451 (ec76064_2162_1_542 (ec76064_2162_1_915 K b) ec76064_2162_1_441)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1331 :
    Real → Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_641 (ec76064_2162_1_606 R (ec76064_2162_1_915 K b))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1333 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1306 K b R ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1340 :
    Real → Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_523 (ec76064_2162_1_1261 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1355 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_874 (ec76064_2162_1_1029 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1374 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_1329 K b ec76064_2162_1_337

omit [Fintype I] in
theorem ec76064_2162_1_1377 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_904 (ec76064_2162_1_1029 K b R)) (ec76064_2162_1_904 (ec76064_2162_1_1029 K b R)) :=
  fun (K b R : Real) ↦ @rfl.{1} Real (ec76064_2162_1_904 (ec76064_2162_1_1029 K b R))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1380 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_1329 K b ec76064_2162_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1382 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_1329 K b ec76064_2162_1_440

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1389 :
    Real → Real → Real → Prop :=
  fun (K b : Real) ↦ @Eq.{1} Real (ec76064_2162_1_1380 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1400 :
    Real → Real :=
  fun (R : Real) ↦ @ec76064_2162_1_87 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec76064_2162_1_290)) (ec76064_2162_1_881 R) ec76064_2162_1_943

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1408 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_685 (ec76064_2162_1_1317 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1409 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_643 M (ec76064_2162_1_1333 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1423 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1331 K b R (ec76064_2162_1_606 R ec76064_2162_1_150)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1459 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_468 (ec76064_2162_1_1380 K b) ec76064_2162_1_435

omit [Fintype I] in
theorem ec76064_2162_1_1464 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110) (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110))))) ec76064_2162_1_658) (nat_lit 1) (Nat.succ (nat_lit 1)) :=
  @ec76064_2162_1_543 ec76064_2162_1_658 (nat_lit 1) (nat_lit 1) (@ec76064_2162_1_265 ec76064_2162_1_658 (nat_lit 2) (@ec76064_2162_1_210 ec76064_2162_1_658 (nat_lit 2) ec76064_2162_1_548))

omit [Fintype I] in
theorem ec76064_2162_1_1466 :
    ∀ (f : Real → Real), @Eq.{1} Real ec76064_2162_1_1180 ec76064_2162_1_1180 → @Eq.{1} Real (f ec76064_2162_1_1180) (f ec76064_2162_1_1180) :=
  @ec76064_2162_1_17 ec76064_2162_1_1180 ec76064_2162_1_1180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1472 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1306 K b R (ec76064_2162_1_988 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1505 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1275 K b R ec76064_2162_1_1180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1516 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_908 R (ec76064_2162_1_1374 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1523 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_908 R (ec76064_2162_1_1382 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1524 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_908 R (ec76064_2162_1_1380 K b)

omit [Fintype I] in
theorem ec76064_2162_1_1526 :
    @Eq.{1} Real (ec76064_2162_1_451 ec76064_2162_1_439 ec76064_2162_1_439) (@Nat.rawCast.{0} Real ec76064_2162_1_325 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec76064_2162_1_451 ec76064_2162_1_439 ec76064_2162_1_439) (nat_lit 1) ec76064_2162_1_325 (@ec76064_2162_1_578 ec76064_2162_1_439 ec76064_2162_1_439 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec76064_2162_1_554 ec76064_2162_1_431 ec76064_2162_1_431 (@Eq.refl.{1} Nat (nat_lit 1)))

omit [Fintype I] in
theorem ec76064_2162_1_1529 :
    @Eq.{1} Real (ec76064_2162_1_451 ec76064_2162_1_440 ec76064_2162_1_439) (@Nat.rawCast.{0} Real ec76064_2162_1_325 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec76064_2162_1_451 ec76064_2162_1_440 ec76064_2162_1_439) (nat_lit 2) ec76064_2162_1_325 (@ec76064_2162_1_578 ec76064_2162_1_440 ec76064_2162_1_439 (nat_lit 2) (nat_lit 1) (nat_lit 2) ec76064_2162_1_554 ec76064_2162_1_430 ec76064_2162_1_431 ec76064_2162_1_60)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1544 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_643 M (ec76064_2162_1_1472 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1545 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1340 K b R ec76064_2162_1_1180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1553 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_590 (ec76064_2162_1_1355 K b R) (ec76064_2162_1_881 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1598 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_468 (ec76064_2162_1_1516 K b R) ec76064_2162_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1610 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_468 (ec76064_2162_1_1524 K b R) ec76064_2162_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1612 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_468 (ec76064_2162_1_1523 K b R) ec76064_2162_1_435

omit [Fintype I] in
theorem ec76064_2162_1_1618 :
    ∀ (K b R : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1612 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec76064_2162_1_1612 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_12 (ec76064_2162_1_1612 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1619 :
    ∀ (K b R : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1610 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec76064_2162_1_1610 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_12 (ec76064_2162_1_1610 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1677 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_590 (ec76064_2162_1_1400 R) (ec76064_2162_1_1355 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1687 :
    ∀ (K b R : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1255 K b R) ec76064_2162_1_150) (ec76064_2162_1_988 K)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1255 K b R) (ec76064_2162_1_988 K)) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec76064_2162_1_1255 K b R) ec76064_2162_1_150 (ec76064_2162_1_988 K) (ec76064_2162_1_988 K) (ec76064_2162_1_1003 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1691 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_590 (ec76064_2162_1_1553 K b R) ec76064_2162_1_1107

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1698 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1230 R (ec76064_2162_1_1612 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1699 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1232 R (ec76064_2162_1_1598 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1723 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_670 (ec76064_2162_1_1698 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1725 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_680 (ec76064_2162_1_1699 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1727 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_685 (ec76064_2162_1_1699 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1751 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_590 (ec76064_2162_1_1677 K b R) ec76064_2162_1_1107

omit [Fintype I] in
theorem ec76064_2162_1_1787 :
    ∀ (K b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_803 K)) (ec76064_2162_1_1090 K b) :=
  fun (K b : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge b (ec76064_2162_1_803 K) (ec76064_2162_1_214 b ec76064_2162_1_150) (ec76064_2162_1_988 K) (ec76064_2162_1_1090 K b) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single b) (ec76064_2162_1_816 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL b ec76064_2162_1_150 (ec76064_2162_1_988 K) (ec76064_2162_1_988 K) (ec76064_2162_1_1003 K))

omit [Fintype I] in
theorem ec76064_2162_1_1830 :
    @Eq.{1} Real ec76064_2162_1_1180 (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110)))) ec76064_2162_1_608 ec76064_2162_1_658) :=
  @ec76064_2162_1_267 ec76064_2162_1_1180 ec76064_2162_1_608 ec76064_2162_1_658 (@ec76064_2162_1_209 ec76064_2162_1_608 ec76064_2162_1_658 (nat_lit 1) (nat_lit 2) (@ec76064_2162_1_609 ec76064_2162_1_608 ec76064_2162_1_882 (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 2) (nat_lit 1) ec76064_2162_1_513 (@ec76064_2162_1_265 ec76064_2162_1_608 (nat_lit 1) ec76064_2162_1_805) ec76064_2162_1_1464 ec76064_2162_1_123 ec76064_2162_1_60)) ec76064_2162_1_511 ec76064_2162_1_690

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1839 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ @ec76064_2162_1_87 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid))) (ec76064_2162_1_1751 K b R) (ec76064_2162_1_1691 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1883 :
    ∀ (R : Real), @Eq.{1} Real R (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1066 R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (R : Real) ↦ @ec76064_2162_1_76 (ec76064_2162_1_1066 R) R ec76064_2162_1_441 ec76064_2162_1_492 (@Eq.mpr.{0} (ec76064_2162_1_1106 R (ec76064_2162_1_1066 R)) (ec76064_2162_1_1106 R (ec76064_2162_1_1066 R)) (@id.{0} (@Eq.{1} Prop (ec76064_2162_1_1106 R (ec76064_2162_1_1066 R)) (ec76064_2162_1_1106 R (ec76064_2162_1_1066 R))) (ec76064_2162_1_719 (fun (_a : Real) ↦ ec76064_2162_1_1106 R (ec76064_2162_1_908 R _a)) ec76064_2162_1_887)) (@Eq.refl.{1} Real (ec76064_2162_1_1066 R)))

omit [Fintype I] in
theorem ec76064_2162_1_1889 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_584 ec76064_2162_1_608) ec76064_2162_1_849 :=
  @ec76064_2162_1_39 ec76064_2162_1_584 ec76064_2162_1_849 ec76064_2162_1_608 ec76064_2162_1_849 ec76064_2162_1_849 (@ec76064_2162_1_19 ec76064_2162_1_584 (nat_lit 1) ec76064_2162_1_798) (@ec76064_2162_1_19 ec76064_2162_1_608 (nat_lit 1) ec76064_2162_1_805) (@ec76064_2162_1_69 ec76064_2162_1_439 ec76064_2162_1_435 ec76064_2162_1_849 ec76064_2162_1_849 ec76064_2162_1_435 ec76064_2162_1_849 (@ec76064_2162_1_54 ec76064_2162_1_439 ec76064_2162_1_439 ec76064_2162_1_435 ec76064_2162_1_439 ec76064_2162_1_435 ec76064_2162_1_849 ec76064_2162_1_1526 (ec76064_2162_1_37 ec76064_2162_1_439) ec76064_2162_1_883) ec76064_2162_1_876 ec76064_2162_1_883)

omit [Fintype I] in
theorem ec76064_2162_1_1947 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) ec76064_2162_1_652 (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real (@Field.toDivisionRing.{0} Real Real.instField)))) ec76064_2162_1_608 ec76064_2162_1_658)) ec76064_2162_1_1107 :=
  @Mathlib.Tactic.CancelDenoms.div_subst.{0} Real Real.instField ec76064_2162_1_584 ec76064_2162_1_652 ec76064_2162_1_652 ec76064_2162_1_608 ec76064_2162_1_658 ec76064_2162_1_1107 (@rfl.{1} Real (ec76064_2162_1_610 ec76064_2162_1_584 ec76064_2162_1_608)) (@Mathlib.Meta.NormNum.isNat_eq_true.{0} Real (@Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec76064_2162_1_187) ec76064_2162_1_1157 ec76064_2162_1_584 (nat_lit 1) (@ec76064_2162_1_327 ec76064_2162_1_1157 (nat_lit 1) (@ec76064_2162_1_209 ec76064_2162_1_652 ec76064_2162_1_658 (nat_lit 1) (nat_lit 1) (@ec76064_2162_1_265 (@ec76064_2162_1_86 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec76064_2162_1_187))) ec76064_2162_1_652 ec76064_2162_1_882) (nat_lit 1) (@ec76064_2162_1_327 (ec76064_2162_1_374 ec76064_2162_1_652 ec76064_2162_1_882) (nat_lit 1) (@ec76064_2162_1_609 ec76064_2162_1_652 ec76064_2162_1_882 (nat_lit 2) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 1) (nat_lit 2) ec76064_2162_1_513 (@ec76064_2162_1_265 ec76064_2162_1_652 (nat_lit 2) ec76064_2162_1_974) ec76064_2162_1_1464 (@Eq.refl.{1} Nat (Nat.mul (nat_lit 2) (nat_lit 1))) ec76064_2162_1_60))))) ec76064_2162_1_798) (@Mathlib.Meta.NormNum.isNat_eq_true.{0} Real ec76064_2162_1_135 (ec76064_2162_1_826 ec76064_2162_1_652) ec76064_2162_1_652 (nat_lit 2) (@Mathlib.Meta.NormNum.isNat_mul.{0} Real Real.semiring ec76064_2162_1_374 ec76064_2162_1_584 ec76064_2162_1_652 (nat_lit 1) (nat_lit 2) (nat_lit 2) ec76064_2162_1_513 ec76064_2162_1_798 ec76064_2162_1_974 ec76064_2162_1_60) ec76064_2162_1_974)

omit [Fintype I] in
theorem ec76064_2162_1_1980 :
    ∀ (R : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_652 R) (ec76064_2162_1_1317 R) :=
  fun (R : Real) ↦ @ec76064_2162_1_1197 R (ec76064_2162_1_1311 R) (ec76064_2162_1_1317 R) ec76064_2162_1_1272 (ec76064_2162_1_1883 R) (@ec76064_2162_1_717 (ec76064_2162_1_1311 R) (ec76064_2162_1_1317 R) ec76064_2162_1_435 (ec76064_2162_1_1317 R) (@ec76064_2162_1_505 (ec76064_2162_1_1066 R) ec76064_2162_1_435 (ec76064_2162_1_1064 R) ec76064_2162_1_435 (ec76064_2162_1_1317 R) (ec76064_2162_1_867 R ec76064_2162_1_441 ec76064_2162_1_1529) ec76064_2162_1_501 (ec76064_2162_1_1326 R)) (ec76064_2162_1_50 (ec76064_2162_1_1311 R)) (ec76064_2162_1_1326 R))

omit [Fintype I] in
theorem ec76064_2162_1_2020 :
    ∀ (K b R : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_652 (ec76064_2162_1_1029 K b R)) (ec76064_2162_1_1612 K b R) :=
  fun (K b R : Real) ↦ @ec76064_2162_1_1197 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1610 K b R) (ec76064_2162_1_1612 K b R) ec76064_2162_1_1272 (@ec76064_2162_1_39 R (ec76064_2162_1_1311 R) (ec76064_2162_1_915 K b) (ec76064_2162_1_1459 K b) (ec76064_2162_1_1610 K b R) (ec76064_2162_1_1883 R) (@ec76064_2162_1_76 (ec76064_2162_1_1380 K b) (ec76064_2162_1_915 K b) ec76064_2162_1_441 ec76064_2162_1_492 (@Eq.mpr.{0} (ec76064_2162_1_1389 K b (ec76064_2162_1_1380 K b)) (ec76064_2162_1_1389 K b (ec76064_2162_1_1380 K b)) (@id.{0} (@Eq.{1} Prop (ec76064_2162_1_1389 K b (ec76064_2162_1_1380 K b)) (ec76064_2162_1_1389 K b (ec76064_2162_1_1380 K b))) (ec76064_2162_1_719 (fun (_a : Real) ↦ ec76064_2162_1_1389 K b (ec76064_2162_1_1329 K b _a)) ec76064_2162_1_887)) (@Eq.refl.{1} Real (ec76064_2162_1_1380 K b)))) (@ec76064_2162_1_69 (ec76064_2162_1_1066 R) ec76064_2162_1_435 (ec76064_2162_1_1459 K b) (ec76064_2162_1_1610 K b R) ec76064_2162_1_435 (ec76064_2162_1_1610 K b R) (@ec76064_2162_1_54 (ec76064_2162_1_1066 R) (ec76064_2162_1_1380 K b) ec76064_2162_1_435 (ec76064_2162_1_1524 K b R) ec76064_2162_1_435 (ec76064_2162_1_1610 K b R) (@Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring ec76064_2162_1_439 (ec76064_2162_1_1380 K b) (ec76064_2162_1_1380 K b) R ec76064_2162_1_441 (@ec76064_2162_1_35 ec76064_2162_1_439 ec76064_2162_1_439 ec76064_2162_1_439 (ec76064_2162_1_915 K b) ec76064_2162_1_441 ec76064_2162_1_1526)) (ec76064_2162_1_37 (ec76064_2162_1_1066 R)) (ec76064_2162_1_1619 K b R)) (ec76064_2162_1_50 (ec76064_2162_1_1459 K b)) (ec76064_2162_1_1619 K b R))) (@ec76064_2162_1_717 (ec76064_2162_1_1610 K b R) (ec76064_2162_1_1612 K b R) ec76064_2162_1_435 (ec76064_2162_1_1612 K b R) (@ec76064_2162_1_505 (ec76064_2162_1_1524 K b R) ec76064_2162_1_435 (ec76064_2162_1_1523 K b R) ec76064_2162_1_435 (ec76064_2162_1_1612 K b R) (@ec76064_2162_1_524 (ec76064_2162_1_1380 K b) (ec76064_2162_1_1382 K b) R ec76064_2162_1_441 (ec76064_2162_1_867 (ec76064_2162_1_915 K b) ec76064_2162_1_441 ec76064_2162_1_1529)) ec76064_2162_1_501 (ec76064_2162_1_1618 K b R)) (ec76064_2162_1_50 (ec76064_2162_1_1610 K b R)) (ec76064_2162_1_1618 K b R))

omit [Fintype I] in
theorem ec76064_2162_1_2044 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1355 K b R) (ec76064_2162_1_881 R)) (ec76064_2162_1_1698 K b R) :=
  fun (K b R : Real) ↦ @ec76064_2162_1_45 (ec76064_2162_1_1355 K b R) (ec76064_2162_1_1612 K b R) (ec76064_2162_1_881 R) (ec76064_2162_1_1317 R) (ec76064_2162_1_1698 K b R) (ec76064_2162_1_2020 K b R) (ec76064_2162_1_1980 R) (@ec76064_2162_1_71 (ec76064_2162_1_1612 K b R) (ec76064_2162_1_1317 R) (ec76064_2162_1_1230 R ec76064_2162_1_435) (ec76064_2162_1_1698 K b R) (@ec76064_2162_1_79 (ec76064_2162_1_1064 R) ec76064_2162_1_435 (ec76064_2162_1_1049 R) ec76064_2162_1_435 (@ec76064_2162_1_545 R ec76064_2162_1_440 ec76064_2162_1_337 ec76064_2162_1_1547) ec76064_2162_1_72) (@ec76064_2162_1_14 (ec76064_2162_1_1612 K b R) ec76064_2162_1_435 (ec76064_2162_1_1612 K b R) (ec76064_2162_1_1049 R) (ec76064_2162_1_1618 K b R)))

omit [Fintype I] in
theorem ec76064_2162_1_2046 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1408 R) (ec76064_2162_1_1612 K b R)) (ec76064_2162_1_1727 K b R) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1400 R) (ec76064_2162_1_1355 K b R)) (ec76064_2162_1_1727 K b R) :=
  fun (K b R : Real) ↦ @ec76064_2162_1_45 (ec76064_2162_1_1400 R) (ec76064_2162_1_1408 R) (ec76064_2162_1_1355 K b R) (ec76064_2162_1_1612 K b R) (ec76064_2162_1_1727 K b R) (@ec76064_2162_1_10 (ec76064_2162_1_881 R) (ec76064_2162_1_1317 R) ec76064_2162_1_943 ec76064_2162_1_840 (ec76064_2162_1_1408 R) (ec76064_2162_1_1980 R) (@ec76064_2162_1_1197 ec76064_2162_1_150 ec76064_2162_1_849 ec76064_2162_1_840 ec76064_2162_1_1272 (@ec76064_2162_1_19 ec76064_2162_1_150 (nat_lit 1) ec76064_2162_1_635) (@ec76064_2162_1_717 ec76064_2162_1_849 ec76064_2162_1_840 ec76064_2162_1_435 ec76064_2162_1_840 (@ec76064_2162_1_505 ec76064_2162_1_439 ec76064_2162_1_435 ec76064_2162_1_440 ec76064_2162_1_435 ec76064_2162_1_840 ec76064_2162_1_1529 ec76064_2162_1_501 ec76064_2162_1_884) ec76064_2162_1_876 ec76064_2162_1_884)) (@ec76064_2162_1_14 (ec76064_2162_1_1317 R) ec76064_2162_1_435 (ec76064_2162_1_1317 R) ec76064_2162_1_440 (ec76064_2162_1_1326 R))) (ec76064_2162_1_2020 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2062 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_1107 ec76064_2162_1_849 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1698 K b R) ec76064_2162_1_849) (ec76064_2162_1_1723 K b R) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1553 K b R) ec76064_2162_1_1107) (ec76064_2162_1_1723 K b R) :=
  fun (K b R : Real) ↦ @ec76064_2162_1_45 (ec76064_2162_1_1553 K b R) (ec76064_2162_1_1698 K b R) ec76064_2162_1_1107 ec76064_2162_1_849 (ec76064_2162_1_1723 K b R) (ec76064_2162_1_2044 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2081 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1698 K b R) ec76064_2162_1_849) (ec76064_2162_1_1723 K b R) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1553 K b R) ec76064_2162_1_1107) (ec76064_2162_1_1723 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2062 K b R ec76064_2162_1_1889

omit [Fintype I] in
theorem ec76064_2162_1_2106 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1400 R) (ec76064_2162_1_1355 K b R)) (ec76064_2162_1_1727 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2046 K b R (@ec76064_2162_1_71 (ec76064_2162_1_1408 R) (ec76064_2162_1_1612 K b R) (ec76064_2162_1_1598 K b R) (ec76064_2162_1_1727 K b R) (@ec76064_2162_1_79 (ec76064_2162_1_1523 K b R) ec76064_2162_1_435 (ec76064_2162_1_1516 K b R) ec76064_2162_1_435 (@ec76064_2162_1_545 R (ec76064_2162_1_1382 K b) (ec76064_2162_1_1374 K b) (@ec76064_2162_1_44 (ec76064_2162_1_915 K b) ec76064_2162_1_441 ec76064_2162_1_440 ec76064_2162_1_337 ec76064_2162_1_1547)) ec76064_2162_1_72) (@ec76064_2162_1_67 (ec76064_2162_1_1317 R) (ec76064_2162_1_1598 K b R) (ec76064_2162_1_1699 K b R) ec76064_2162_1_440 (@ec76064_2162_1_67 ec76064_2162_1_435 (ec76064_2162_1_1598 K b R) (ec76064_2162_1_1598 K b R) (ec76064_2162_1_1064 R) (ec76064_2162_1_56 (ec76064_2162_1_1598 K b R)))))

omit [Fintype I] in
theorem ec76064_2162_1_2112 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1553 K b R) ec76064_2162_1_1107) (ec76064_2162_1_1723 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2081 K b R (@ec76064_2162_1_71 (ec76064_2162_1_1698 K b R) ec76064_2162_1_849 ec76064_2162_1_813 (ec76064_2162_1_1723 K b R) ec76064_2162_1_1667 (@ec76064_2162_1_14 (ec76064_2162_1_1698 K b R) ec76064_2162_1_435 (ec76064_2162_1_1698 K b R) ec76064_2162_1_332 (ec76064_2162_1_12 (ec76064_2162_1_1698 K b R))))

omit [Fintype I] in
theorem ec76064_2162_1_2119 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_1107 ec76064_2162_1_849 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1727 K b R) ec76064_2162_1_849) (ec76064_2162_1_1725 K b R) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1677 K b R) ec76064_2162_1_1107) (ec76064_2162_1_1725 K b R) :=
  fun (K b R : Real) ↦ @ec76064_2162_1_45 (ec76064_2162_1_1677 K b R) (ec76064_2162_1_1727 K b R) ec76064_2162_1_1107 ec76064_2162_1_849 (ec76064_2162_1_1725 K b R) (ec76064_2162_1_2106 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2141 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1727 K b R) ec76064_2162_1_849) (ec76064_2162_1_1725 K b R) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1677 K b R) ec76064_2162_1_1107) (ec76064_2162_1_1725 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2119 K b R ec76064_2162_1_1889

omit [Fintype I] in
theorem ec76064_2162_1_2176 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec76064_2162_1_1677 K b R) ec76064_2162_1_1107) (ec76064_2162_1_1725 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2141 K b R (@ec76064_2162_1_71 (ec76064_2162_1_1727 K b R) ec76064_2162_1_849 ec76064_2162_1_813 (ec76064_2162_1_1725 K b R) ec76064_2162_1_1667 (@Mathlib.Tactic.Ring.Common.add_pf_add_overlap.{0} Real Real.instCommSemiring ec76064_2162_1_440 (ec76064_2162_1_1699 K b R) ec76064_2162_1_332 ec76064_2162_1_435 ec76064_2162_1_407 (ec76064_2162_1_1699 K b R) (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec76064_2162_1_825 (nat_lit 1) ec76064_2162_1_231 (@ec76064_2162_1_238 ec76064_2162_1_825 (nat_lit 1) (@ec76064_2162_1_793 ec76064_2162_1_332 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) ec76064_2162_1_551 ec76064_2162_1_794 ec76064_2162_1_343 (@Eq.refl.{1} Int (Int.ofNat (nat_lit 1)))))) (ec76064_2162_1_12 (ec76064_2162_1_1699 K b R))))

omit [Fintype I] in
theorem ec76064_2162_1_2198 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_1691 K b R) (ec76064_2162_1_1723 K b R) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1725 K b R) (ec76064_2162_1_1723 K b R)) ec76064_2162_1_435 → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1751 K b R) (ec76064_2162_1_1691 K b R)) ec76064_2162_1_435 :=
  fun (K b R : Real) ↦ @ec76064_2162_1_10 (ec76064_2162_1_1751 K b R) (ec76064_2162_1_1725 K b R) (ec76064_2162_1_1691 K b R) (ec76064_2162_1_1723 K b R) ec76064_2162_1_435 (ec76064_2162_1_2176 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2406 :
    ∀ (K b R : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1725 K b R) (ec76064_2162_1_1723 K b R)) ec76064_2162_1_435 → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1751 K b R) (ec76064_2162_1_1691 K b R)) ec76064_2162_1_435 :=
  fun (K b R : Real) ↦ ec76064_2162_1_2198 K b R (ec76064_2162_1_2112 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2425 :
    ∀ (K b R : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_2162_1_1751 K b R) (ec76064_2162_1_1691 K b R)) ec76064_2162_1_435 :=
  fun (K b R : Real) ↦ ec76064_2162_1_2406 K b R (@ec76064_2162_1_36 ec76064_2162_1_407 (ec76064_2162_1_1699 K b R) ec76064_2162_1_332 (ec76064_2162_1_1698 K b R) ec76064_2162_1_435 (@ec76064_2162_1_238 (ec76064_2162_1_680 ec76064_2162_1_332) (nat_lit 0) (@ec76064_2162_1_637 ec76064_2162_1_407 ec76064_2162_1_332 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec76064_2162_1_551 (@ec76064_2162_1_220 ec76064_2162_1_407 (nat_lit 1) (@Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec76064_2162_1_231 (nat_lit 1))) ec76064_2162_1_343 ec76064_2162_1_94)) (@ec76064_2162_1_36 (ec76064_2162_1_1064 R) (ec76064_2162_1_1598 K b R) (ec76064_2162_1_1049 R) (ec76064_2162_1_1612 K b R) ec76064_2162_1_435 (@ec76064_2162_1_65 ec76064_2162_1_440 ec76064_2162_1_337 R ec76064_2162_1_441 (@ec76064_2162_1_238 (ec76064_2162_1_685 ec76064_2162_1_337) (nat_lit 0) (@ec76064_2162_1_793 ec76064_2162_1_337 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) (Int.ofNat (nat_lit 0)) ec76064_2162_1_551 ec76064_2162_1_794 ec76064_2162_1_339 ec76064_2162_1_94))) (@ec76064_2162_1_36 (ec76064_2162_1_1516 K b R) ec76064_2162_1_435 (ec76064_2162_1_1523 K b R) ec76064_2162_1_435 ec76064_2162_1_435 (@ec76064_2162_1_65 (ec76064_2162_1_1374 K b) (ec76064_2162_1_1382 K b) R ec76064_2162_1_441 (@ec76064_2162_1_65 ec76064_2162_1_337 ec76064_2162_1_440 (ec76064_2162_1_915 K b) ec76064_2162_1_441 (@ec76064_2162_1_238 (ec76064_2162_1_468 ec76064_2162_1_337 ec76064_2162_1_440) (nat_lit 0) (@ec76064_2162_1_637 ec76064_2162_1_337 ec76064_2162_1_440 (Int.negOfNat (nat_lit 2)) (Int.ofNat (nat_lit 2)) (Int.ofNat (nat_lit 0)) ec76064_2162_1_551 ec76064_2162_1_339 ec76064_2162_1_794 ec76064_2162_1_94)))) (ec76064_2162_1_56 ec76064_2162_1_435))))

omit [Fintype I] in
theorem ec76064_2162_1_2428 :
    ∀ (K b R : Real), @Eq.{1} Real ec76064_2162_1_152 ec76064_2162_1_435 → @Eq.{1} Real (ec76064_2162_1_1839 K b R) ec76064_2162_1_152 :=
  fun (K b R : Real) ↦ @Mathlib.Tactic.Ring.of_eq.{1} Real (ec76064_2162_1_1839 K b R) ec76064_2162_1_152 ec76064_2162_1_435 (ec76064_2162_1_2425 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2430 :
    ∀ (K b R : Real), @Eq.{1} Real (ec76064_2162_1_1839 K b R) ec76064_2162_1_152 :=
  fun (K b R : Real) ↦ ec76064_2162_1_2428 K b R (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec76064_2162_1_152 ec76064_2162_1_645)

omit [Fintype I] in
theorem ec76064_2162_1_2433 :
    ∀ (K b R : Real), @Eq.{1} Prop (ec76064_2162_1_630 (ec76064_2162_1_1839 K b R)) (ec76064_2162_1_630 ec76064_2162_1_152) :=
  fun (K b R : Real) ↦ @ec76064_2162_1_11 (ec76064_2162_1_1839 K b R) ec76064_2162_1_152 ec76064_2162_1_630 (ec76064_2162_1_2430 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2439 :
    ∀ (K b R : Real), ec76064_2162_1_200 (ec76064_2162_1_1839 K b R) ec76064_2162_1_434 → ec76064_2162_1_200 ec76064_2162_1_152 ec76064_2162_1_434 :=
  fun (K b R : Real) ↦ @Eq.mp.{0} (ec76064_2162_1_200 (ec76064_2162_1_1839 K b R) ec76064_2162_1_434) (ec76064_2162_1_200 ec76064_2162_1_152 ec76064_2162_1_434) (ec76064_2162_1_2433 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2635 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_932 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2636 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_899 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2639 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_739 K b

omit [Fintype I] in
theorem ec76064_2162_1_2641 :
    ∀ (K b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b (ec76064_2162_1_803 K)) (ec76064_2162_1_1090 K b) :=
  fun (K b : Real) ↦ ec76064_2162_1_1787 K b

omit [Fintype I] in
theorem ec76064_2162_1_2644 :
    ∀ (K b : Real), Not (ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K)) → @LT.lt.{0} Real Real.instLT (ec76064_2162_1_785 K) (ec76064_2162_1_2635 K b) :=
  fun (K b : Real) (h : Not (ec76064_2162_1_30 (ec76064_2162_1_932 K b) (ec76064_2162_1_785 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_2162_1_2635 K b) (ec76064_2162_1_785 K) h

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2694 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_932 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2696 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_992 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2709 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1080 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2713 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1053 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2731 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1751 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2733 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1261 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2734 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1545 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2735 :
    Real → Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1340 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2767 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1430 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2769 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1501 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2779 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1458 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2811 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2769 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2816 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2779 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_13 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_90 :
    Real :=
  @ec76064_4235_1_2 (@ec76064_4235_1_41 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_146 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_128 K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_196 :
    Real :=
  ec76064_4235_1_87 ec76064_4235_1_90 ec76064_4235_1_98

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_284 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_4235_1_120 ec76064_4235_1_196 (ec76064_4235_1_17 I ec_h0)

omit [Fintype I] in
theorem ec76064_4235_1_287 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_4235_1_81)))))) ec76064_4235_1_68 → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_4235_1_81)))))) b → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_4235_1_81)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec76064_4235_1_81))) ec76064_4235_1_68 b) :=
  @div_pos.{0} Real ec76064_4235_1_81 Real.partialOrder ec76064_4235_1_193 ec76064_4235_1_68

omit [Fintype I] in
theorem ec76064_4235_1_334 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) ec76064_4235_1_90 :=
  @Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec76064_4235_1_90 (nat_lit 2) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec76064_4235_1_76 ec76064_4235_1_90 (nat_lit 2) (@Eq.refl.{1} Real (@ec76064_4235_1_2 (@ec76064_4235_1_6 ec76064_4235_1_88 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))))) (@Eq.refl.{1} Bool (ec76064_4235_1_72 (nat_lit 2)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_693 :
    Nat → Real → Real :=
  fun (L : Nat) (K : Real) ↦ ec76064_4235_1_308 L K

omit [Fintype I] in
theorem ec76064_4235_1_708 :
    ∀ (L : Nat) (K : Real), Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K)) → @LT.lt.{0} Real Real.instLT (ec76064_4235_1_137 K) (ec76064_4235_1_693 L K) :=
  fun (L : Nat) (K : Real) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_308 L K) (ec76064_4235_1_137 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec76064_4235_1_693 L K) (ec76064_4235_1_137 K) h

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittDifferential
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two Witt lemmas for A and DenseOpen

* Witt vectors of a subring, as a subring.
* For polynomial evaluation, the new slot at positive index j contributes
  via the differential with a Frobenius twist; the residual is what one
  gets by setting slots from j on to zero in the inputs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}

omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩

/-! ## New slot acts by differential -/

section
variable [CharP R p]

@[expose] def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)

end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_UnipotentSubstitution
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary moves for unipotent substitutions and linear changes
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}

lemma monomial_succ (e : σ →₀ ℕ) (i : σ) :
    monomial (e + Finsupp.single i 1) (1 : R) = monomial e 1 * X i := by
  rw [X, monomial_mul_monomial, mul_one]

lemma price_weight (p : ℕ) (H : ℝ) (e : Exps I m) :
    Finsupp.weight (price p H) e = H * shiftEn p e := by
  simp only [shiftEn, Finsupp.weight_apply, Finsupp.sum, price, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma dev_nn [Fintype I] (p : ℕ) (D : ℝ) (e : Exps I m) :
    0 ≤ dev p D e := Finset.sum_nonneg fun _ _ => abs_nonneg _

variable (p) [Fact p.Prime] [CharP R p] [Fintype I]

open OAI.NumberTheory.ABC.Witt in
lemma mix_energy (M : Matrix I I R) (e f : Exps I m)
    (hf : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support) :
    shiftEn p f ≤ shiftEn p e := by
  unfold shiftEn
  refine Deg.aeval (Deg.monomial le_rfl) ?_ _ hf
  intro s
  refine Deg.sum fun j _ => ?_
  simpa only [zero_add] using (Deg.mul (Deg.C le_rfl) (Deg.X le_rfl))

variable [DecidableEq I]

def zrow (i : I) : Exps I m →+ ℤ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℤ) ^ (s.2.val + 1) else 0

omit [Fact p.Prime] [Fintype I] in
lemma zrow_cast (i : I) (e : Exps I m) :
    (zrow p i e : ℝ) = rowWt p i e := by
  simp [zrow, rowWt, Finsupp.weight_apply, Finsupp.sum]

variable (d : I → Rˣ)

lemma diag_monomial (e : Exps I m) :
    aeval (mix p (Matrix.diagonal (fun i => (d i : R))) X)
      (monomial e (1 : R)) = monomial e (((∏ i, d i ^ zrow p i e) : Rˣ) : R) := by
  induction e using exps_induction with
  | zero => simp
  | step e s ih =>
    have h : mix p (Matrix.diagonal (fun i => (d i : R))) X s =
        monomial (Finsupp.single s 1)
          (((∏ i, d i ^ zrow p i (Finsupp.single s 1)) : Rˣ) : R) := by
      suffices C (iterateFrobenius R p (s.2.val + 1) (d s.1)) * X s =
          monomial (Finsupp.single s 1) ((d s.1 ^ ((p : ℤ) ^ (s.2.val + 1)) : Rˣ) : R) by
        simpa [mix, Matrix.diagonal_apply, zrow, Finsupp.weight_apply, apply_ite]
      rw [iterateFrobenius_def, ← Int.natCast_pow, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [X, C_mul_monomial, mul_one]
    rw [monomial_succ, map_mul, ih, aeval_X, h, monomial_mul_monomial]
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [map_add, zpow_add]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_UniversalIdentity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generic equality to universal equality

A polynomial identity on the Witt vectors x, N(x)/Z(x), valid for symbolic slots over
the field of rational functions of the base slots, specializes whenever Z(x)
is invertible, even when some other denominators used in its derivation are not.
To see this just work universally over the localization at Z.

This file also derives paths in generic coordinates from the implicit lemma.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {I : Type} {p m : ℕ} [Fact p.Prime]

variable {R S : Type} [CommRing R] [CommRing S]

lemma map_waeval [Algebra (ZMod p) R] [Algebra (ZMod p) S]
    (x : I → W p (m+1) R) (x' : I → W p (m+1) S)
    (φ : R →+* S) (h : ∀ i, W.map φ (x i) = x' i)
    (P : WP I (m+1) (ZMod p)) :
    φ (waeval x P) = waeval x' P := by
  let f : R →ₐ[ZMod p] S := ⟨φ, DFunLike.congr_fun (Subsingleton.elim
    (φ.comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) S))⟩
  have : f.comp (waeval x) = waeval x' := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, n⟩
    rw [AlgHom.comp_apply, waeval, aeval_X, waeval, aeval_X]
    change φ ((x i).slot n) = _
    rw [← W.slot_map, h]
  exact DFunLike.congr_fun this P

variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

/-- x,y lie on the graph of the rational chart. -/
@[expose] def OnGraph (x y : I → W p (m+1) R) : Prop :=
  IsUnit (W.base (aeval x Z)) ∧ ∀ i, aeval x (N i) = aeval x Z * y i

@[expose] def diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    (x y : I → W p (m+1) R) : R :=
  W.base (aeval x Z) ^ (2 * Fintype.card I * D) * waeval (Sum.elim x y) G -
    W.base (aeval x (clearedJacobian Z N)) ^ D * waeval x F

section symbolic

variable [Algebra (ZMod p) R] (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)

/-- Symbolic Witt coordinates with base supplied by u. -/
@[expose] def symbolic (m : ℕ) (i : I) : W p (m+1) (PosPoly I m R) :=
  W.mk (Fin.cases (C (u (X i))) (fun n => X (i, n)))

lemma symbolic_base (i : I) :
    W.base (symbolic u m i) = C (u (X i)) := rfl

lemma symbolic_slot (i : I) (n : Fin m) :
    (symbolic u m i).slot n.succ = X (i, n) := rfl

lemma integral_X (i : I) : integral u (X i) = u (X i) := by simp [integral]

lemma symbolic_base_eval (m : ℕ) (P : MvPolynomial I ℤ) :
    W.base (aeval (symbolic u m) P) = C (integral u P) :=
  int_eval _ W.base (C.comp (integral u)) (by simp [symbolic_base, integral_X]) P

lemma symbolic_ext (φ : PosPoly I m R →+* S) (x : I → W p (m+1) S)
    (hb : ∀ i, φ (C (u (X i))) = W.base (x i))
    (hn : ∀ i n, φ (X (i, n)) = (x i).slot n.succ) (i : I) :
    W.map φ (symbolic u m i) = x i :=
  W.ext (Fin.cases (hb i) (hn i))

end symbolic

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable [DecidableEq I]

variable [Fintype I]

@[expose] def positive (y : I → W p (m+1) S) (j : I × Fin m) : S :=
  (y j.1).slot j.2.succ

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_RationalChart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma decompose_weight (v : I → ℝ) (e : Exps I m) :
    Finsupp.weight (fun j => v j.1 * (p : ℝ) ^ (j.2.val + 1)) e =
    ∑ i, v i * rowWt p i e := by
  classical
  simp only [rowWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp [mul_ite, mul_left_comm]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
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

@[reducible] noncomputable def ec70422_944_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) ec70422_944_1_23

@[reducible] noncomputable def ec70422_944_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec70422_944_1_23

@[reducible] noncomputable def ec70422_944_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_944_1_23

@[reducible] noncomputable def ec70422_944_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70422_944_1_23

theorem ec70422_944_1_46 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec70422_944_1_39 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec70422_944_1_39 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70422_944_1_39

theorem ec70422_944_1_123 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70422_944_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec70422_944_1_23)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_944_1_89 ec70422_944_1_23 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 36) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1421) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 67108864) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_279 :
    Real → Nat :=
  fun (n : Real) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.generatorBound (ec70422_1298_1_227 n)

omit [Fintype I] in
theorem ec70422_1298_1_293 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1298_1_57)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1298_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1298_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1298_1_57) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false n ec70422_1298_1_57 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_302 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_228 n)

omit [Fintype I] in
theorem ec70422_1298_1_303 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1298_1_306 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1298_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1298_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n)) :=
  fun (n : Real) ↦ (ec70422_1298_1_293 n).2.1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_346 :
    Real → Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_323 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_347 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_279 n)

omit [Fintype I] in
theorem ec70422_1298_1_368 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_347 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_347 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1298_1_347 n)

omit [Fintype I] in
theorem ec70422_1298_1_369 :
    ∀ (n a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_347 n) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_347 n) c) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec70422_1298_1_347 n)

omit [Fintype I] in
theorem ec70422_1298_1_370 :
    ∀ (n y a b c : Real), @Eq.{1} Real (ec70422_1298_1_347 n) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_347 n) y) c :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1298_1_347 n)

omit [Fintype I] in
theorem ec70422_1298_1_374 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) ec70422_1298_1_65 (ec70422_1298_1_227 n))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast ec70422_1298_1_65) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1298_1_227 n))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec70422_1298_1_65 (ec70422_1298_1_227 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_375 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_347 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_404 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_393 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_406 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_114 (ec70422_1298_1_347 n)

omit [Fintype I] in
theorem ec70422_1298_1_414 :
    ∀ (n b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1298_1_69 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_347 n) ec70422_1298_1_69) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_347 n) c) :=
  fun (n : Real) ↦ ec70422_1298_1_369 n ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_416 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_346 n ec70422_1298_1_152

omit [Fintype I] in
theorem ec70422_1298_1_436 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70422_1298_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70422_1298_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1298_1_152 ec70422_1298_1_69 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec70422_1298_1_66)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_462 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_450 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_464 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_406 n ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_489 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_477 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_508 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_450 n) ec70422_1298_1_152

omit [Fintype I] in
theorem ec70422_1298_1_522 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_440 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1298_1_440 n) ec70422_1298_1_50)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1298_1_440 n) ec70422_1298_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1298_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_440 n)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_440 n) → @LE.le.{0} Real Real.instLE (ec70422_1298_1_440 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1298_1_440 n) ec70422_1298_1_50) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec70422_1298_1_440 n) ec70422_1298_1_50 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec70422_1298_1_545 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_541 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_541 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1298_1_541 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_546 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_541 n)

omit [Fintype I] in
theorem ec70422_1298_1_548 :
    @LE.le.{0} Real Real.instLE ec70422_1298_1_152 ec70422_1298_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_1298_1_152 ec70422_1298_1_69 ec70422_1298_1_436

omit [Fintype I] in
theorem ec70422_1298_1_571 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_565 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_565 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1298_1_565 n)

omit [Fintype I] in
theorem ec70422_1298_1_573 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_567 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1298_1_567 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_586 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_567 n)

omit [Fintype I] in
theorem ec70422_1298_1_594 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ec70422_1298_1_52 (ec70422_1298_1_551 n))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast ec70422_1298_1_52) (ec70422_1298_1_551 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec70422_1298_1_52 (ec70422_1298_1_551 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_632 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_114 (ec70422_1298_1_541 n) ec70422_1298_1_69

omit [Fintype I] in
theorem ec70422_1298_1_634 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1298_1_632 n)) (ec70422_1298_1_632 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec70422_1298_1_632 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_659 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_629 n ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_663 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_627 n ec70422_1298_1_69

omit [Fintype I] in
theorem ec70422_1298_1_678 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_152 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 ec70422_1298_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1298_1_152 ec70422_1298_1_69 ec70422_1298_1_436)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_723 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_406 n (ec70422_1298_1_541 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_740 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_723 n)

omit [Fintype I] in
theorem ec70422_1298_1_741 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_731 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_731 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1298_1_731 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_742 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_733 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_763 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_114 (ec70422_1298_1_723 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_775 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_406 n (ec70422_1298_1_632 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_793 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_767 n ec70422_1298_1_69

omit [Fintype I] in
theorem ec70422_1298_1_877 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec70422_1298_1_279 n) (ec70422_1298_1_852 n))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1298_1_279 n)) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1298_1_852 n))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec70422_1298_1_279 n) (ec70422_1298_1_852 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_887 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_767 n (ec70422_1298_1_632 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_893 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_119 (ec70422_1298_1_279 n) (ec70422_1298_1_852 n))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_895 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_893 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_896 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_406 n (ec70422_1298_1_857 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_902 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_896 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_903 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_406 n (ec70422_1298_1_859 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_904 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_763 n (ec70422_1298_1_733 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_908 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_904 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_919 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_406 n (ec70422_1298_1_887 n)

omit [Fintype I] in
theorem ec70422_1298_1_1055 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_896 n) (ec70422_1298_1_903 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70422_1298_1_347 n) (ec70422_1298_1_857 n) (ec70422_1298_1_859 n) (ec70422_1298_1_896 n) (ec70422_1298_1_903 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1298_1_896 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1298_1_903 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec70422_1298_1_679 n) (ec70422_1298_1_509 n))

omit [Fintype I] in
theorem ec70422_1298_1_1094 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_903 n) (ec70422_1298_1_904 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70422_1298_1_723 n) (ec70422_1298_1_731 n) (ec70422_1298_1_733 n) (ec70422_1298_1_903 n) (ec70422_1298_1_904 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1298_1_763 n (ec70422_1298_1_731 n)) (ec70422_1298_1_903 n) (ec70422_1298_1_919 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1298_1_723 n) (ec70422_1298_1_731 n) (ec70422_1298_1_775 n) (ec70422_1298_1_793 n) (ec70422_1298_1_919 n) (ec70422_1298_1_370 n (ec70422_1298_1_541 n) (ec70422_1298_1_464 n) (ec70422_1298_1_632 n) (ec70422_1298_1_775 n) (ec70422_1298_1_368 n) (ec70422_1298_1_545 n) (ec70422_1298_1_414 n (ec70422_1298_1_632 n) (ec70422_1298_1_632 n) (ec70422_1298_1_634 n))) (ec70422_1298_1_741 n) (ec70422_1298_1_369 n (ec70422_1298_1_632 n) (ec70422_1298_1_793 n) (ec70422_1298_1_887 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec70422_1298_1_731 n) (ec70422_1298_1_632 n) ec70422_1298_1_69 (ec70422_1298_1_632 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec70422_1298_1_632 n))))) (ec70422_1298_1_370 n (ec70422_1298_1_859 n) (ec70422_1298_1_464 n) (ec70422_1298_1_887 n) (ec70422_1298_1_919 n) (ec70422_1298_1_368 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1298_1_731 n) (ec70422_1298_1_541 n) (ec70422_1298_1_793 n) (ec70422_1298_1_632 n) (ec70422_1298_1_887 n) (ec70422_1298_1_741 n) (ec70422_1298_1_545 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec70422_1298_1_731 n) ec70422_1298_1_69 (ec70422_1298_1_632 n) (ec70422_1298_1_632 n) (ec70422_1298_1_634 n))) (ec70422_1298_1_414 n (ec70422_1298_1_887 n) (ec70422_1298_1_887 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec70422_1298_1_887 n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1298_1_904 n)) (ec70422_1298_1_594 n)

omit [Fintype I] in
theorem ec70422_1298_1_1437 :
    ∀ (n : Real), Not (@LE.le.{0} Real Real.instLE (ec70422_1298_1_893 n) (ec70422_1298_1_393 n)) → @LT.lt.{0} Real Real.instLT (ec70422_1298_1_393 n) (ec70422_1298_1_893 n) :=
  fun (n : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1298_1_893 n) (ec70422_1298_1_393 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_1298_1_893 n) (ec70422_1298_1_393 n) h

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_12 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_23 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

omit [Fintype I] in
theorem ec70422_1646_1_29 :
    ∀ (n : Real) (n_1 : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n_1) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_42 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_23 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1646_1_48 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1646_1_15 I ec_h0)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70422_1646_1_15 I ec_h0)).1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_60 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec70422_1646_1_12 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_66 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec70422_1646_1_12 n)

omit [Fintype I] in
theorem ec70422_1646_1_69 :
    ∀ (K : Real), @Eq.{1} Real (ec70422_1646_1_47 K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1646_1_47 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_76 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec70422_1646_1_12 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1646_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec70422_1646_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_87 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_47 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec70422_1646_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1646_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1646_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_137 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1646_1_81 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_141 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_81 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec70422_1646_1_89

omit [Fintype I] in
theorem ec70422_1646_1_190 :
    @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1646_1_96 ec70422_1646_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_229 :
    Real → Nat :=
  fun (n : Real) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.generatorBound (ec70422_1646_1_202 n)

omit [Fintype I] in
theorem ec70422_1646_1_256 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_73)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1646_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_73) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (ec70422_1646_1_29 n ec70422_1646_1_73 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec70422_1646_1_257 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_72)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1646_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_72) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (ec70422_1646_1_29 n ec70422_1646_1_72 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec70422_1646_1_260 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1646_1_263 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1646_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n)) :=
  fun (n : Real) ↦ (ec70422_1646_1_256 n).2.1

omit [Fintype I] in
theorem ec70422_1646_1_264 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1646_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1646_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n)) :=
  fun (n : Real) ↦ (ec70422_1646_1_257 n).2.1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_346 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec70422_1646_1_75)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_353 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_334 K)

omit [Fintype I] in
theorem ec70422_1646_1_363 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_334 K) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_334 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_334 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_369 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1646_1_344 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_370 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_342 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_371 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_344 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_375 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_340 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_380 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_348 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_387 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_370 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_390 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1646_1_346

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_391 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_354 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_393 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1646_1_375 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_394 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1646_1_375 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_397 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec70422_1646_1_390

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_399 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_385 n)

omit [Fintype I] in
theorem ec70422_1646_1_411 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec70422_1646_1_229 n) (ec70422_1646_1_215 n))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1646_1_229 n)) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1646_1_215 n))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec70422_1646_1_229 n) (ec70422_1646_1_215 n)

omit [Fintype I] in
theorem ec70422_1646_1_432 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1646_1_346) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec70422_1646_1_346 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_445 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_340 n) ec70422_1646_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_461 :
    Real → Nat :=
  fun (n : Real) ↦ @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec70422_1646_1_229 n) (ec70422_1646_1_215 n)

omit [Fintype I] in
theorem ec70422_1646_1_475 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec70422_1646_1_461 n)) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70422_1646_1_461 n)).1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_496 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_17 (ec70422_1646_1_461 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_519 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_496 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_520 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1646_1_496 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_552 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_122 (ec70422_1646_1_17 (ec70422_1646_1_229 n)) (ec70422_1646_1_17 (ec70422_1646_1_215 n))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_559 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_527 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_576 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_552 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_607 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_642 :
    Real → Real → Real :=
  fun (n K : Real) ↦ ec70422_1646_1_244 K (ec70422_1646_1_496 n)

omit [Fintype I] in
theorem ec70422_1646_1_658 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_642 n K) (ec70422_1646_1_642 n K) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1646_1_642 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_666 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_671 :
    Real → Real → Real :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1646_1_642 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_674 :
    Real → Real → Real :=
  fun (n K : Real) ↦ ec70422_1646_1_244 K (ec70422_1646_1_552 n)

omit [Fintype I] in
theorem ec70422_1646_1_676 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_666 n I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1646_1_666 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_677 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (y a b c : Real), @Eq.{1} Real (ec70422_1646_1_666 n I ec_h0) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) c :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1646_1_666 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_678 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (b : Real), (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) b → False) → @LT.lt.{0} Real Real.instLT b (ec70422_1646_1_666 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70422_1646_1_666 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_685 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_695 :
    Real → Real → Real :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_674 n K)

omit [Fintype I] in
theorem ec70422_1646_1_729 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1646_1_89 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_89) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) c) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_731 :
    Real → (I : Type) → Fintype.{0} I → Real → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_122 (ec70422_1646_1_666 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_763 :
    Real → Real → Real :=
  fun (n K : Real) ↦ ec70422_1646_1_122 (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_773 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_731 n I ec_h0 (ec70422_1646_1_47 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_795 :
    Real → Real → Real :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_763 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_810 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_773 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_814 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_731 n I ec_h0 ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_853 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_353 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_854 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_731 n I ec_h0 (ec70422_1646_1_324 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_858 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_731 n I ec_h0 (ec70422_1646_1_339 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_859 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_854 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_893 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_731 n I ec_h0 (ec70422_1646_1_470 K)

omit [Fintype I] in
theorem ec70422_1646_1_1179 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_334 K)) (ec70422_1646_1_893 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_677 n I ec_h0 (ec70422_1646_1_334 K) (ec70422_1646_1_814 n I ec_h0) (ec70422_1646_1_470 K) (ec70422_1646_1_893 n K I ec_h0) (ec70422_1646_1_676 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1646_1_334 K)) (ec70422_1646_1_729 n I ec_h0 (ec70422_1646_1_470 K) (ec70422_1646_1_470 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec70422_1646_1_470 K)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1767 :
    Real → Real → Real :=
  fun (n K : Real) ↦ ec70422_1646_1_763 n K

omit [Fintype I] in
theorem ec70422_1646_1_1768 :
    ∀ (n K : Real), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_502 n) (ec70422_1646_1_1767 n K) :=
  fun (n K : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_1646_1_1767 n K) (ec70422_1646_1_502 n) h

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1773 :
    Real → Real → Real :=
  fun (n K : Real) ↦ ec70422_1646_1_674 n K

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1776 :
    Real → Real → Real :=
  fun (n K : Real) ↦ ec70422_1646_1_671 n K

omit [Fintype I] in
theorem ec70422_1646_1_1777 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_642 n K) (ec70422_1646_1_642 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_658 n K

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1778 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_137 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1779 :
    Real → Real → Real :=
  fun (n K : Real) ↦ ec70422_1646_1_642 n K

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1788 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_666 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1789 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_666 n I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_676 n I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1790 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_814 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1793 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (b : Real), (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) b → False) → @LT.lt.{0} Real Real.instLT b (ec70422_1646_1_666 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_678 n I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1794 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_854 n K I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1799 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_858 n K I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1811 :
    Real → Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_773 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1812 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → @LT.lt.{0} Real Real.instLT ec70422_1646_1_89 (ec70422_1646_1_1794 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_1646_1_1794 n K I ec_h0) ec70422_1646_1_89 h

omit [Fintype I] in
theorem ec70422_1646_1_1813 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_1794 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (ec70422_1646_1_1794 n K I ec_h0) ec70422_1646_1_190 (ec70422_1646_1_1812 n K I ec_h0 h)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_5 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_51 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_55 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_90 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144) (ec70422_1919_1_55 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_100 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1919_1_55 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_101 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec70422_1919_1_5 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_112 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec70422_1919_1_55 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1919_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec70422_1919_1_76

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec70422_1919_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec70422_1919_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec70422_1919_1_65

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1919_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1919_1_65

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1919_1_72

omit [Fintype I] in
theorem ec70422_1919_1_157 :
    @Eq.{1} Real ec70422_1919_1_125 ec70422_1919_1_125 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_168 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1919_1_116 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 524293) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_189 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 34360262661) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_205 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 67108864) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70422_1919_1_125

omit [Fintype I] in
theorem ec70422_1919_1_271 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1919_1_109) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec70422_1919_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_288 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1919_1_221 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_323 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70422_1919_1_221 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_330 :
    Real → Nat :=
  fun (n : Real) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.generatorBound (@Nat.floor.{0} Real Real.semiring Real.partialOrder ec70422_1919_1_86 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_353 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1919_1_130 ec70422_1919_1_65

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_361 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_221 n) n

omit [Fintype I] in
theorem ec70422_1919_1_365 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1919_1_109)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1919_1_109)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1919_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1919_1_109) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true n ec70422_1919_1_109 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] in
theorem ec70422_1919_1_375 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1919_1_378 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1919_1_109)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70422_1919_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n)) :=
  fun (n : Real) ↦ (ec70422_1919_1_365 n).2.1

omit [Fintype I] in
theorem ec70422_1919_1_441 :
    ∀ (n y a b c : Real), @Eq.{1} Real (ec70422_1919_1_434 n) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1919_1_434 n) y) c :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1919_1_434 n)

omit [Fintype I] in
theorem ec70422_1919_1_453 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1919_1_434 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1919_1_434 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70422_1919_1_434 n)

omit [Fintype I] in
theorem ec70422_1919_1_496 :
    ∀ (n b : Real), (@LE.le.{0} Real Real.instLE (ec70422_1919_1_486 n) b → False) → @LT.lt.{0} Real Real.instLT b (ec70422_1919_1_486 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70422_1919_1_486 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_502 :
    Real :=
  ec70422_1919_1_42 (ec70422_1919_1_62 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec70422_1919_1_109)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_506 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1919_1_484 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_513 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32768) (ec70422_1919_1_484 n)

omit [Fintype I] in
theorem ec70422_1919_1_514 :
    ∀ (b : Real), Not (@LE.le.{0} Real Real.instLE ec70422_1919_1_502 b) → @LT.lt.{0} Real Real.instLT b ec70422_1919_1_502 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec70422_1919_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_515 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70422_1919_1_486 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_519 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70422_1919_1_492

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_520 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70422_1919_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_530 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1919_1_492

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_531 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1919_1_494 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_534 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1919_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_536 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec70422_1919_1_515 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_538 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32768) (ec70422_1919_1_515 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_539 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2147483648) (ec70422_1919_1_506 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_542 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 26) ec70422_1919_1_519

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_543 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec70422_1919_1_520

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_545 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1919_1_530

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_547 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1919_1_519

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_549 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32768) (ec70422_1919_1_531 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_550 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70422_1919_1_519

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_560 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec70422_1919_1_534

omit [Fintype I] in
theorem ec70422_1919_1_593 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70422_1919_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec70422_1919_1_502 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
theorem ec70422_1919_1_627 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1919_1_604 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec70422_1919_1_604 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec70422_1919_1_604 n)

omit [Fintype I] in
theorem ec70422_1919_1_655 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70422_1919_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec70422_1919_1_125)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1919_1_502 ec70422_1919_1_125 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
theorem ec70422_1919_1_667 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70422_1919_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70422_1919_1_125)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1919_1_519 ec70422_1919_1_125 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_669 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1919_1_211 ec70422_1919_1_542

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_686 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_288 n) ec70422_1919_1_550

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_703 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_537 n) (ec70422_1919_1_434 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_737 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_460 ec70422_1919_1_502 (ec70422_1919_1_249 n)

omit [Fintype I] in
theorem ec70422_1919_1_739 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec70422_1919_1_108 ec70422_1919_1_502 (nat_lit 10) :=
  @ec70422_1919_1_142 ec70422_1919_1_502 (nat_lit 10) (@Eq.refl.{1} Real (ec70422_1919_1_42 (ec70422_1919_1_62 ec70422_1919_1_148 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))))

omit [Fintype I] in
theorem ec70422_1919_1_897 :
    @LE.le.{0} Real Real.instLE ec70422_1919_1_502 ec70422_1919_1_201 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_1919_1_502 ec70422_1919_1_201 ec70422_1919_1_655

omit [Fintype I] in
theorem ec70422_1919_1_907 :
    @LE.le.{0} Real Real.instLE ec70422_1919_1_125 ec70422_1919_1_519 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1919_1_519 ec70422_1919_1_125 ec70422_1919_1_667

omit [Fintype I] in
theorem ec70422_1919_1_1000 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1919_1_431 n) n :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1919_1_431 n) n (ec70422_1919_1_431 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge n ec70422_1919_1_125 (ec70422_1919_1_431 n) ec70422_1919_1_125 (ec70422_1919_1_431 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n) ec70422_1919_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec70422_1919_1_431 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n)

omit [Fintype I] in
theorem ec70422_1919_1_1047 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec70422_1919_1_24) ec70422_1919_1_131 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real ec70422_1919_1_2))) n ec70422_1919_1_125) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @lt_add_of_lt_of_pos.{0} Real ec70422_1919_1_2 ec70422_1919_1_24 _ ec70422_1919_1_125 ec70422_1919_1_131 n (@lt_of_lt_of_le.{0} Real ec70422_1919_1_24 ec70422_1919_1_131 ec70422_1919_1_502 n (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec70422_1919_1_502 (nat_lit 10) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ec70422_1919_1_739 (@Eq.refl.{1} Bool (ec70422_1919_1_124 (nat_lit 10)))) hn) (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec70422_1919_1_125 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec70422_1919_1_142 ec70422_1919_1_125 (nat_lit 1) ec70422_1919_1_138) (@Eq.refl.{1} Bool (ec70422_1919_1_124 (nat_lit 1))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1048 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_282 (ec70422_1919_1_1019 n) (ec70422_1919_1_737 n)

omit [Fintype I] in
theorem ec70422_1919_1_1135 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1919_1_197 n (ec70422_1919_1_434 n)) (ec70422_1919_1_537 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1919_1_197 n (ec70422_1919_1_434 n)) (ec70422_1919_1_537 n) (ec70422_1919_1_694 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge n (ec70422_1919_1_434 n) (ec70422_1919_1_431 n) (ec70422_1919_1_604 n) (ec70422_1919_1_694 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n) (ec70422_1919_1_453 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL n ec70422_1919_1_125 (ec70422_1919_1_604 n) (ec70422_1919_1_604 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec70422_1919_1_604 n)))) (ec70422_1919_1_441 n n (ec70422_1919_1_604 n) (ec70422_1919_1_431 n) (ec70422_1919_1_694 n) (ec70422_1919_1_453 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR n (ec70422_1919_1_604 n) ec70422_1919_1_125 (ec70422_1919_1_604 n) (ec70422_1919_1_627 n)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1246 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_168 I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1264 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), Not (@LE.le.{0} Real Real.instLE (ec70422_1919_1_116 I ec_h0) (ec70422_1919_1_486 n)) → @LT.lt.{0} Real Real.instLT (ec70422_1919_1_486 n) (ec70422_1919_1_1247 I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1919_1_116 I ec_h0) (ec70422_1919_1_486 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_1919_1_1247 I ec_h0) (ec70422_1919_1_486 n) h

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_IntegerEstimate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian inequality

The chart at each place is chosen independently. The estimate allows moving chart
coefficients and requires explicit degree and height bounds on the equations
that the integer tuple must avoid.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Jacobian (clearedJacobian)

/-- Choose finitely many rational coordinate systems ("charts") on affine
space, with Jacobians J. Given an integer tuple x along with integer values
of every chart there, all of height ≤ H. From the volume in x-coordinates
compute change of volume:

* at each prime, to the chosen chart (Jacobian J);
* at infinity, to log-coordinates in the chosen chart (Jacobian J divided
  by the product of the coordinates).

The sum of log sizes of these scalings is at most H/n. By the product
formula we can clear denominators by a common factor, as in `clearedJacobian`.

Assume dimensions and degrees bounded by n. Assume x avoids small-height
relations (up to degree T(n) and log coefficient height H/c), where T
denotes a fixed iterate of exp. The threshold on H and ratio of H to chart
coefficient log height may depend on c as well as n, again via an absolute
tower T. Thus the result applies when the chart coefficients have height o(H)
and x is algebraically independent over small elements in a search model.
-/
@[expose] def IntegerJacobianEstimate (t : ℕ) : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Nonempty A]
    (n c H : ℝ), 10 ≤ n → 1 ≤ c → exp^[t] (n+c) ≤ H →
    Fintype.card I ≤ n → Fintype.card A ≤ n →
  ∀ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z.totalDegree ≤ n → (∀ a i, (N a i).totalDegree ≤ n) →
    (∀ m, |((Z.coeff m : ℤ) : ℝ)| ≤ exp (H / exp^[t] (n+c))) →
    (∀ a i m, |(((N a i).coeff m : ℤ) : ℝ)| ≤ exp (H / exp^[t] (n+c))) →
  ∀ (x : I → ℤ) (y : A → I → ℤ),
    (∀ i, |(x i : ℝ)| ≤ exp H) →
    (∀ a i, |(y a i : ℝ)| ≤ exp H) →
    (∀ a i, y a i ≠ 0) →
    eval x Z ≠ 0 →
    (∀ a, eval x (clearedJacobian Z (N a)) ≠ 0) →
    (∀ a i, eval x (N a i) = eval x Z * y a i) →
    (∀ p : MvPolynomial I ℤ, p ≠ 0 → p.totalDegree ≤ exp^[t] n →
      (∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp (H/c)) → eval x p ≠ 0) →
  ∀ chart : Place ℚ → A,
    Gauge.mean (fun v : Place ℚ =>
      log (v.abv (eval x (clearedJacobian Z (N (chart v))))) -
      Gauge.arch v (∑ i, log |(y (chart v) i : ℝ)|)) ≤ H/n

/-- An absolute tower height for the integer Jacobian estimate. No effort is
made to optimize it. -/
@[expose] def IntegerJacobianBound : Prop := IntegerJacobianEstimate 100

end OAI.NumberTheory.EffectiveVojta.Jacobian
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

@[reducible] noncomputable def ec97860_945_1_3 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n

@[reducible] noncomputable def ec97860_945_1_13 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp n)

@[reducible] noncomputable def ec97860_945_1_19 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_945_1_6 n)

@[reducible] noncomputable def ec97860_945_1_29 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_945_1_15 n)

@[reducible] noncomputable def ec97860_945_1_39 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_945_1_21 n)

@[reducible] noncomputable def ec97860_945_1_41 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_945_1_31 n)

@[reducible] noncomputable def ec97860_945_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) ec97860_945_1_26

@[reducible] noncomputable def ec97860_945_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec97860_945_1_26

@[reducible] noncomputable def ec97860_945_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec97860_945_1_26

@[reducible] noncomputable def ec97860_945_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec97860_945_1_26

@[reducible] noncomputable def ec97860_945_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec97860_945_1_26

@[reducible] noncomputable def ec97860_945_1_51 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_945_1_32 n)

theorem ec97860_945_1_56 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec97860_945_1_44 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec97860_945_1_44 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec97860_945_1_44

@[reducible] noncomputable def ec97860_945_1_89 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_945_1_85 n)

@[reducible] noncomputable def ec97860_945_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec97860_945_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14) ec97860_945_1_91

@[reducible] noncomputable def ec97860_945_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec97860_945_1_91

theorem ec97860_945_1_100 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec97860_945_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec97860_945_1_26)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec97860_945_1_87 ec97860_945_1_26 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec97860_945_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec97860_945_1_46 ec97860_945_1_92

@[reducible] noncomputable def ec97860_1489_1_4 :
    Real → Real → Real :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n c

@[reducible] noncomputable def ec97860_1489_1_28 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n

@[reducible] noncomputable def ec97860_1489_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_86 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec97860_1489_1_28 n)

@[reducible] noncomputable def ec97860_1489_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec97860_1489_1_51

@[reducible] noncomputable def ec97860_1489_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec97860_1489_1_55

@[reducible] noncomputable def ec97860_1489_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec97860_1489_1_52

@[reducible] noncomputable def ec97860_1489_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec97860_1489_1_51

@[reducible] noncomputable def ec97860_1489_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_167 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec97860_1489_1_134

theorem ec97860_1489_1_183 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec97860_1489_1_157 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec97860_1489_1_157 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec97860_1489_1_157

theorem ec97860_1489_1_209 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec97860_1489_1_172 n) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (ec97860_1489_1_172 n))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec97860_1489_1_172 n)).1

@[reducible] noncomputable def ec97860_1489_1_245 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_172 n)

@[reducible] noncomputable def ec97860_1489_1_275 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec97860_1489_1_245 n)

@[reducible] noncomputable def ec97860_1489_1_364 :
    Real → Real → Real :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_340 n c)

@[reducible] noncomputable def ec97860_1489_1_369 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec97860_1489_1_87 ec97860_1489_1_92)))

@[reducible] noncomputable def ec97860_1489_1_371 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec97860_1489_1_354

@[reducible] noncomputable def ec97860_1489_1_376 :
    Real → Real → Real :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_357 n c)

@[reducible] noncomputable def ec97860_1489_1_377 :
    Real → Real → Real :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_1489_1_364 n c)

@[reducible] noncomputable def ec97860_1489_1_379 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec97860_1489_1_369

@[reducible] noncomputable def ec97860_1489_1_380 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec97860_1489_1_369

@[reducible] noncomputable def ec97860_1489_1_383 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec97860_1489_1_371

@[reducible] noncomputable def ec97860_1489_1_384 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec97860_1489_1_369

@[reducible] noncomputable def ec97860_1489_1_385 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec97860_1489_1_369

@[reducible] noncomputable def ec97860_1489_1_388 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 14) ec97860_1489_1_369

@[reducible] noncomputable def ec97860_1489_1_390 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_374 n)

@[reducible] noncomputable def ec97860_1489_1_399 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec97860_1489_1_390 n)

@[reducible] noncomputable def ec97860_1489_1_402 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec97860_1489_1_390 n)

@[reducible] noncomputable def ec97860_1489_1_417 :
    Real → Real → Real :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_1489_1_340 n c) ec97860_1489_1_139

theorem ec97860_1489_1_447 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec97860_1489_1_354) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec97860_1489_1_91)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec97860_1489_1_354 ec97860_1489_1_91 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec97860_1489_1_456 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec97860_1489_1_374 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_1489_1_374 n) ec97860_1489_1_82)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_1489_1_374 n) ec97860_1489_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec97860_1489_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_374 n)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec97860_1489_1_374 n) → @LE.le.{0} Real Real.instLE (ec97860_1489_1_374 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_1489_1_374 n) ec97860_1489_1_82) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec97860_1489_1_374 n) ec97860_1489_1_82 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec97860_1489_1_457 :
    Real :=
  ec97860_1489_1_167 ec97860_1489_1_379

@[reducible] noncomputable def ec97860_1489_1_458 :
    Real :=
  ec97860_1489_1_167 ec97860_1489_1_388

theorem ec97860_1489_1_463 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_1489_1_374 n) ec97860_1489_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec97860_1489_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_374 n))) :=
  fun (n : Real) ↦ (ec97860_1489_1_456 n).2.1

@[reducible] noncomputable def ec97860_1489_1_509 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_503 n)

@[reducible] noncomputable def ec97860_1489_1_519 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec97860_1489_1_509 n)

@[reducible] noncomputable def ec97860_1489_1_552 :
    Real → Real → Real :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_540 n c)

@[reducible] noncomputable def ec97860_1489_1_1007 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_376 n c

@[reducible] noncomputable def ec97860_1489_1_1008 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_552 n c

theorem ec97860_1489_1_1014 :
    ∀ (n c : Real), Not (@LE.le.{0} Real Real.instLE (ec97860_1489_1_540 n c) (ec97860_1489_1_357 n c)) → @LT.lt.{0} Real Real.instLT (ec97860_1489_1_1010 n c) (ec97860_1489_1_1012 n c) :=
  fun (n c : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec97860_1489_1_540 n c) (ec97860_1489_1_357 n c))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec97860_1489_1_1012 n c) (ec97860_1489_1_1010 n c) h

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_6 :
    ∀ (n : Real) (n_1 : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n_1) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_37 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_98 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec97860_2686_1_37 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_113 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec97860_2686_1_37 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec97860_2686_1_85

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec97860_2686_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec97860_2686_1_94

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec97860_2686_1_83

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec97860_2686_1_96

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec97860_2686_1_83

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec97860_2686_1_85

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_213 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec97860_2686_1_78 A ec_h2) (ec97860_2686_1_31 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_78 A ec_h2)) (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_31 I ec_h0))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec97860_2686_1_78 A ec_h2) (ec97860_2686_1_31 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10625) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_242 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_244 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 42471420) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_250 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10609) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_251 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec97860_2686_1_165 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_253 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 999998) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_259 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024287) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_263 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_165 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_276 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2975) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_277 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4255) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1127424) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_280 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 999999) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_287 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_157 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_291 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 42471424) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_305 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_313 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec97860_2686_1_305

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_332 :
    (A : Type) → Fintype.{0} A → Real → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_287 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_511 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec97860_2686_1_178 ec97860_2686_1_83

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_551 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec97860_2686_1_139)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec97860_2686_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec97860_2686_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec97860_2686_1_139) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (ec97860_2686_1_6 n ec97860_2686_1_139 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_559 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_564 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec97860_2686_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec97860_2686_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n)) :=
  fun (n : Real) ↦ (ec97860_2686_1_551 n).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_766 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_743 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_778 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_745 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_783 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec97860_2686_1_150 ec97860_2686_1_164)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_790 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec97860_2686_1_757

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_791 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec97860_2686_1_751 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_801 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_751 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_802 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec97860_2686_1_766 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_803 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec97860_2686_1_766 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_804 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32768) (ec97860_2686_1_766 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_810 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec97860_2686_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_811 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_800 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_814 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec97860_2686_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_816 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec97860_2686_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_819 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec97860_2686_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_829 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec97860_2686_1_790

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_835 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_709 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_841 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec97860_2686_1_283) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec97860_2686_1_160)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec97860_2686_1_283 ec97860_2686_1_160 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec97860_2686_1_116)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_848 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec97860_2686_1_234) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec97860_2686_1_160)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec97860_2686_1_234 ec97860_2686_1_160 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec97860_2686_1_150)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_896 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec97860_2686_1_757) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec97860_2686_1_757 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_901 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec97860_2686_1_876

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_911 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_743 n) ec97860_2686_1_248

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_946 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_783 ec97860_2686_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec97860_2686_1_85 ec97860_2686_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_978 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec97860_2686_1_901

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_995 :
    ∀ (n c H : Real) (I : Type) {f : @MvPolynomial.{0, 0} I Int Int.instCommSemiring}, @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n (ec97860_2686_1_914 n c H) f → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int I Int.instCommSemiring f)) n :=
  fun (n c H : Real) (I : Type) ↦ @OAI.NumberTheory.Transcendence.Arith.IntMvSize.deg.{0} I n (ec97860_2686_1_914 n c H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1037 :
    Real :=
  ec97860_2686_1_313 ec97860_2686_1_810

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1040 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec97860_2686_1_783) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec97860_2686_1_160)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec97860_2686_1_783 ec97860_2686_1_160 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1046 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_263 I ec_h0) ec97860_2686_1_814

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1073 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_157 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1117 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_1076 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1150 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_1123 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1178 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec97860_2686_1_1150 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1191 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_283 ec97860_2686_1_235 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec97860_2686_1_283 ec97860_2686_1_235 ec97860_2686_1_841

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1253 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_283

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1299 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_1283 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1311 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec97860_2686_1_1299 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1491 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_783 ec97860_2686_1_160 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec97860_2686_1_783 ec97860_2686_1_160 ec97860_2686_1_1040

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1494 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_160 ec97860_2686_1_783 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec97860_2686_1_783 ec97860_2686_1_160 ec97860_2686_1_1040

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1713 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_783 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 ec97860_2686_1_783 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec97860_2686_1_1494

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1798 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_160 ec97860_2686_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_85 ec97860_2686_1_1494 ec97860_2686_1_946

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2505 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_263 I ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2549 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_287 A ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2574 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1178 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2577 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_791 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2582 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1253 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2587 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1311 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2591 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1150 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2597 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1299 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2652 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2549 A ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2661 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2577 I A ec_h0 ec_h2

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealIdentity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial identity in the derivative ideal

`identity` gives the elimination step in the gluing argument. Compared with
the manuscript's elimination lemma, it allows smaller derivative weight and
looser degree bounds, with an explicit lower bound on the characteristic.

We apply the high-index projection method from `OAI.NumberTheory.ABC.Zero`
at full Witt length. `DerivativeIdealFiltration` tracks membership of
Frobenius powers of derivatives in a fixed ideal, including degree bounds
for the multipliers. In the product rule one factor in each summand supplies
membership. The other can be absorbed into the multipliers.

`DerivativeIdealDescent` uses Wronskians to annihilate the tangent derivatives
at level `k > 0`. Raising to a bounded power, differentiating and taking
a Frobenius root lowers the level from `k` to `k - 1` and the index bound
from `p ^ k` to `p ^ (k - 1)`. At level zero the degree bound forces the
resulting polynomial to depend only on base slots. Its certified ideal
membership yields the required polynomial identity.

We start with a fourth power and bound the degree cost of descent by a
triple exponential in the initial parameter.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (jump rise)
open Real (exp)

/-! ## Degree bounds for the descent

We control (quantity + 1) by *double* exponentials, absorbing squarings
by increments in the argument.
-/

theorem bound_jump {x : ℝ} {n : ℕ} (h : (n : ℝ) + 1 ≤ exp (exp x)) (b : ℕ) :
    (jump^[b] n : ℝ) + 1 ≤ exp (exp (x + b)) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    apply le_trans _ (exp_step _)
    refine le_trans ?_ (mul_le_mul ih ih (by positivity) (by positivity))
    rw [jump, Nat.cast_mul, Nat.cast_add_one]
    rw [mul_add, mul_one]
    gcongr
    simp

theorem bound_rise {a : ℝ} {b k : ℕ} (ha : 10 ≤ a) (hb : b ≤ a) (hk : k ≤ a) :
    ((rise b)^[k] ⌈4 * a⌉₊ : ℝ) ≤ exp^[3] a := by
  have ha₀ : 0 ≤ a := by linarith
  have base : 4 * a + 2 ≤ exp (exp a) := by
    have h : 4 * a + 2 ≤ a + a * (a + 1) := by nlinarith only [ha]
    linarith only [h, exp_lower ha, Real.add_one_le_exp (exp a)]
  have aux (i : ℕ) :
      ((rise b)^[i] ⌈4 * a⌉₊ : ℝ) + 1 ≤ exp (exp (a + i * (b + 1 : ℝ))) := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
      linarith only [base, Nat.ceil_lt_add_one (show 0 ≤ 4 * a by positivity)]
    | succ i ih =>
      have hf : 2 * (b + 1 : ℝ) ≤ exp (exp (a + i * (b + 1 : ℝ) + b)) := by
        apply le_trans (le_trans (by linarith only [ha, hb]) base)
        gcongr
        rw [add_assoc]
        exact le_add_of_nonneg_right (by positivity)
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul,
        ← add_assoc, ← add_assoc]
      apply le_trans _ (exp_step _)
      refine le_trans ?_ (mul_le_mul hf (bound_jump ih b) (by positivity) (by positivity))
      rw [rise, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one]
      rw [mul_add (2 * _), mul_one]
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) b]
  refine (le_add_of_nonneg_right zero_le_one).trans ((aux k).trans ?_)
  change _ ≤ exp (exp (exp a))
  gcongr
  apply le_trans _ (exp_lower ha)
  gcongr

/-! ## The identity -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

variable {B K H : ℝ}

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_4474_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_6 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B

omit g in
@[reducible] noncomputable def ec48127_4474_1_8 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K

omit g in
@[reducible] noncomputable def ec48127_4474_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917696) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec48127_4474_1_0

omit g in
@[reducible] noncomputable def ec48127_4474_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) ec48127_4474_1_23

omit g in
@[reducible] noncomputable def ec48127_4474_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) ec48127_4474_1_15

omit g in
@[reducible] noncomputable def ec48127_4474_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_10

omit g in
@[reducible] noncomputable def ec48127_4474_1_39 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48127_4474_1_6 B)

omit g in
@[reducible] noncomputable def ec48127_4474_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4474_1_9

omit g in
@[reducible] noncomputable def ec48127_4474_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec48127_4474_1_24

omit g in
@[reducible] noncomputable def ec48127_4474_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec48127_4474_1_4

omit g in
@[reducible] noncomputable def ec48127_4474_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) ec48127_4474_1_1

omit g in
@[reducible] noncomputable def ec48127_4474_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_4474_1_5

omit g in
@[reducible] noncomputable def ec48127_4474_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec48127_4474_1_2

omit g in
@[reducible] noncomputable def ec48127_4474_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) ec48127_4474_1_22

omit g in
@[reducible] noncomputable def ec48127_4474_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917696) ec48127_4474_1_19

omit g in
@[reducible] noncomputable def ec48127_4474_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_4474_1_29

omit g in
@[reducible] noncomputable def ec48127_4474_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_53

omit g in
@[reducible] noncomputable def ec48127_4474_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_4474_1_27

omit g in
@[reducible] noncomputable def ec48127_4474_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_48

omit g in
@[reducible] noncomputable def ec48127_4474_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_53

omit g in
@[reducible] noncomputable def ec48127_4474_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_48

omit g in
@[reducible] noncomputable def ec48127_4474_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_4474_1_27

omit g in
@[reducible] noncomputable def ec48127_4474_1_65 :
    Nat :=
  ec48127_4474_1_62 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_66 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec48127_4474_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec48127_4474_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec48127_4474_1_30

omit g in
@[reducible] noncomputable def ec48127_4474_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec48127_4474_1_45

omit g in
@[reducible] noncomputable def ec48127_4474_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) ec48127_4474_1_52

omit g in
@[reducible] noncomputable def ec48127_4474_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec48127_4474_1_51

omit g in
@[reducible] noncomputable def ec48127_4474_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) ec48127_4474_1_47

omit g in
@[reducible] noncomputable def ec48127_4474_1_71 :
    Nat :=
  ec48127_4474_1_60 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec48127_4474_1_46

omit g in
@[reducible] noncomputable def ec48127_4474_1_74 :
    Nat :=
  ec48127_4474_1_63 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) ec48127_4474_1_31

omit g in
@[reducible] noncomputable def ec48127_4474_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) ec48127_4474_1_33

omit g in
@[reducible] noncomputable def ec48127_4474_1_77 :
    Nat :=
  ec48127_4474_1_57 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec48127_4474_1_30

omit g in
@[reducible] noncomputable def ec48127_4474_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_36

omit g in
@[reducible] noncomputable def ec48127_4474_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4474_1_44

omit g in
@[reducible] noncomputable def ec48127_4474_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_70

omit g in
@[reducible] noncomputable def ec48127_4474_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_70

omit g in
@[reducible] noncomputable def ec48127_4474_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_82

omit g in
@[reducible] noncomputable def ec48127_4474_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_82

omit g in
@[reducible] noncomputable def ec48127_4474_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5479424) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_76

omit g in
@[reducible] noncomputable def ec48127_4474_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_76

omit g in
@[reducible] noncomputable def ec48127_4474_1_109 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_4474_1_74

omit g in
@[reducible] noncomputable def ec48127_4474_1_113 :
    Nat :=
  ec48127_4474_1_57 ec48127_4474_1_19

omit g in
@[reducible] noncomputable def ec48127_4474_1_114 :
    Nat :=
  ec48127_4474_1_92 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec48127_4474_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78

omit g in
@[reducible] noncomputable def ec48127_4474_1_116 :
    Nat :=
  ec48127_4474_1_101 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_119 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4474_1_77

omit g in
@[reducible] noncomputable def ec48127_4474_1_120 :
    Nat :=
  ec48127_4474_1_62 ec48127_4474_1_19

omit g in
@[reducible] noncomputable def ec48127_4474_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) ec48127_4474_1_75

omit g in
@[reducible] noncomputable def ec48127_4474_1_125 :
    Nat :=
  ec48127_4474_1_60 ec48127_4474_1_5

omit g in
@[reducible] noncomputable def ec48127_4474_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_81

omit g in
@[reducible] noncomputable def ec48127_4474_1_128 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4474_1_71

omit g in
@[reducible] noncomputable def ec48127_4474_1_129 :
    Nat :=
  ec48127_4474_1_90 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_131 :
    Nat :=
  ec48127_4474_1_98 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_132 :
    Nat :=
  ec48127_4474_1_104 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_135 :
    Nat :=
  Nat.mul (nat_lit 5479423) ec48127_4474_1_65

omit g in
@[reducible] noncomputable def ec48127_4474_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec48127_4474_1_67

omit g in
@[reducible] noncomputable def ec48127_4474_1_140 :
    Nat :=
  ec48127_4474_1_91 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1687945472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1687945472) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1687945472))

omit g in
@[reducible] noncomputable def ec48127_4474_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_126

omit g in
@[reducible] noncomputable def ec48127_4474_1_151 :
    Nat :=
  ec48127_4474_1_91 ec48127_4474_1_1

omit g in
@[reducible] noncomputable def ec48127_4474_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26524) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26524))

omit g in
@[reducible] noncomputable def ec48127_4474_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

omit g in
@[reducible] noncomputable def ec48127_4474_1_154 :
    Nat :=
  Nat.mul (nat_lit 5479424) ec48127_4474_1_129

omit g in
@[reducible] noncomputable def ec48127_4474_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47824))

omit g in
@[reducible] noncomputable def ec48127_4474_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

omit g in
@[reducible] noncomputable def ec48127_4474_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21917704))

omit g in
@[reducible] noncomputable def ec48127_4474_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_4474_1_55 ec48127_4474_1_25

omit g in
@[reducible] noncomputable def ec48127_4474_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit g in
@[reducible] noncomputable def ec48127_4474_1_166 :
    Nat :=
  ec48127_4474_1_92 ec48127_4474_1_9

omit g in
@[reducible] noncomputable def ec48127_4474_1_167 :
    Nat :=
  ec48127_4474_1_90 ec48127_4474_1_1

omit g in
@[reducible] noncomputable def ec48127_4474_1_170 :
    Nat :=
  Nat.mul (nat_lit 6375) ec48127_4474_1_116

omit g in
@[reducible] noncomputable def ec48127_4474_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

omit g in
@[reducible] noncomputable def ec48127_4474_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26268) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26268))

omit g in
@[reducible] noncomputable def ec48127_4474_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit g in
@[reducible] noncomputable def ec48127_4474_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec48127_4474_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917696) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917696) (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21917696))

omit g in
theorem ec48127_4474_1_184 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec48127_4474_1_32)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec48127_4474_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48127_4474_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec48127_4474_1_32) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true B ec48127_4474_1_32 (@Eq.refl.{1} Bool Bool.true)).2

omit g in
@[reducible] noncomputable def ec48127_4474_1_185 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec48127_4474_1_128

omit g in
theorem ec48127_4474_1_189 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit g in
@[reducible] noncomputable def ec48127_4474_1_190 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5479421)) ec48127_4474_1_119

omit g in
theorem ec48127_4474_1_191 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec48127_4474_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48127_4474_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B)) :=
  fun (B : Real) ↦ (ec48127_4474_1_184 B).2.1

omit g in
@[reducible] noncomputable def ec48127_4474_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_149

omit g in
@[reducible] noncomputable def ec48127_4474_1_195 :
    Nat :=
  ec48127_4474_1_98 ec48127_4474_1_44

omit g in
@[reducible] noncomputable def ec48127_4474_1_200 :
    Nat :=
  ec48127_4474_1_92 ec48127_4474_1_44

omit g in
@[reducible] noncomputable def ec48127_4474_1_201 :
    Nat :=
  ec48127_4474_1_104 ec48127_4474_1_33

omit g in
@[reducible] noncomputable def ec48127_4474_1_210 :
    Nat :=
  ec48127_4474_1_91 ec48127_4474_1_47

omit g in
theorem ec48127_4474_1_226 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4474_1_59 K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec48127_4474_1_50 B K H g)

omit g in
@[reducible] noncomputable def ec48127_4474_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_193

omit g in
@[reducible] noncomputable def ec48127_4474_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_227

omit g in
@[reducible] noncomputable def ec48127_4474_1_243 :
    Nat :=
  Nat.add ec48127_4474_1_135 ec48127_4474_1_113

omit g in
@[reducible] noncomputable def ec48127_4474_1_245 :
    Nat :=
  Nat.add ec48127_4474_1_109 ec48127_4474_1_125

omit g in
@[reducible] noncomputable def ec48127_4474_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_239

omit g in
@[reducible] noncomputable def ec48127_4474_1_249 :
    Nat → Nat :=
  Nat.add ec48127_4474_1_243

omit g in
@[reducible] noncomputable def ec48127_4474_1_250 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_240 B)

omit g in
@[reducible] noncomputable def ec48127_4474_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec48127_4474_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec48127_4474_1_4 ec48127_4474_1_25 ec48127_4474_1_157

omit g in
@[reducible] noncomputable def ec48127_4474_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec48127_4474_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec48127_4474_1_24 ec48127_4474_1_26 ec48127_4474_1_153

omit g in
@[reducible] noncomputable def ec48127_4474_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_247

omit g in
@[reducible] noncomputable def ec48127_4474_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit g in
@[reducible] noncomputable def ec48127_4474_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_255

omit g in
@[reducible] noncomputable def ec48127_4474_1_263 :
    Nat :=
  Nat.add ec48127_4474_1_210 ec48127_4474_1_140

omit g in
@[reducible] noncomputable def ec48127_4474_1_265 :
    Nat :=
  Nat.add ec48127_4474_1_114 ec48127_4474_1_195

omit g in
@[reducible] noncomputable def ec48127_4474_1_266 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48127_4474_1_258

omit g in
@[reducible] noncomputable def ec48127_4474_1_267 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_4474_1_258

omit g in
@[reducible] noncomputable def ec48127_4474_1_268 :
    Nat :=
  Nat.add ec48127_4474_1_154 ec48127_4474_1_151

omit g in
@[reducible] noncomputable def ec48127_4474_1_269 :
    Nat :=
  Nat.add ec48127_4474_1_195 ec48127_4474_1_131

omit g in
@[reducible] noncomputable def ec48127_4474_1_270 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_250 B) (ec48127_4474_1_8 K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_262

omit g in
@[reducible] noncomputable def ec48127_4474_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_276

omit g in
@[reducible] noncomputable def ec48127_4474_1_289 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_278 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_283

omit g in
theorem ec48127_4474_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec48127_4474_1_246 ec48127_4474_1_35) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec48127_4474_1_35) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec48127_4474_1_35) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec48127_4474_1_246 ec48127_4474_1_35 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
@[reducible] noncomputable def ec48127_4474_1_304 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_293

omit g in
@[reducible] noncomputable def ec48127_4474_1_305 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_293

omit g in
@[reducible] noncomputable def ec48127_4474_1_307 :
    Nat :=
  ec48127_4474_1_304 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_309 :
    Nat :=
  ec48127_4474_1_305 (nat_lit 1)

omit g in
theorem ec48127_4474_1_311 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48127_4474_1_258) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec48127_4474_1_59)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48127_4474_1_258 ec48127_4474_1_59 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit g in
@[reducible] noncomputable def ec48127_4474_1_313 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_10

omit g in
@[reducible] noncomputable def ec48127_4474_1_314 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4474_1_309

omit g in
@[reducible] noncomputable def ec48127_4474_1_315 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_10

omit g in
@[reducible] noncomputable def ec48127_4474_1_317 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_36

omit g in
@[reducible] noncomputable def ec48127_4474_1_318 :
    Nat :=
  Nat.mul (nat_lit 1) ec48127_4474_1_315

omit g in
@[reducible] noncomputable def ec48127_4474_1_320 :
    Nat :=
  Nat.add ec48127_4474_1_167 ec48127_4474_1_263

omit g in
@[reducible] noncomputable def ec48127_4474_1_321 :
    Nat :=
  Nat.add ec48127_4474_1_166 ec48127_4474_1_269

omit g in
@[reducible] noncomputable def ec48127_4474_1_322 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_36

omit g in
@[reducible] noncomputable def ec48127_4474_1_323 :
    Nat :=
  Nat.mul (nat_lit 594) ec48127_4474_1_313

omit g in
@[reducible] noncomputable def ec48127_4474_1_327 :
    Nat :=
  ec48127_4474_1_17 ec48127_4474_1_314

omit g in
@[reducible] noncomputable def ec48127_4474_1_331 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_81

omit g in
@[reducible] noncomputable def ec48127_4474_1_335 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_81

omit g in
@[reducible] noncomputable def ec48127_4474_1_337 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec48127_4474_1_330

omit g in
@[reducible] noncomputable def ec48127_4474_1_340 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_126

omit g in
@[reducible] noncomputable def ec48127_4474_1_341 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_126

omit g in
@[reducible] noncomputable def ec48127_4474_1_348 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_149

omit g in
@[reducible] noncomputable def ec48127_4474_1_349 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_149

omit g in
@[reducible] noncomputable def ec48127_4474_1_357 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_193

omit g in
@[reducible] noncomputable def ec48127_4474_1_358 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_193

omit g in
@[reducible] noncomputable def ec48127_4474_1_359 :
    Nat :=
  Nat.mul (nat_lit 3) ec48127_4474_1_348

omit g in
@[reducible] noncomputable def ec48127_4474_1_362 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_227

omit g in
@[reducible] noncomputable def ec48127_4474_1_364 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_227

omit g in
@[reducible] noncomputable def ec48127_4474_1_366 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_239

omit g in
@[reducible] noncomputable def ec48127_4474_1_367 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_239

omit g in
@[reducible] noncomputable def ec48127_4474_1_371 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_247

omit g in
@[reducible] noncomputable def ec48127_4474_1_372 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_247

omit g in
@[reducible] noncomputable def ec48127_4474_1_375 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_255

omit g in
@[reducible] noncomputable def ec48127_4474_1_376 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_255

omit g in
@[reducible] noncomputable def ec48127_4474_1_379 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_262

omit g in
@[reducible] noncomputable def ec48127_4474_1_380 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_262

omit g in
@[reducible] noncomputable def ec48127_4474_1_385 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_276

omit g in
@[reducible] noncomputable def ec48127_4474_1_386 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_4474_1_379

omit g in
@[reducible] noncomputable def ec48127_4474_1_391 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_276

omit g in
@[reducible] noncomputable def ec48127_4474_1_404 :
    Nat :=
  ec48127_4474_1_305 ec48127_4474_1_283

omit g in
@[reducible] noncomputable def ec48127_4474_1_408 :
    Nat :=
  ec48127_4474_1_304 ec48127_4474_1_283

omit g in
@[reducible] noncomputable def ec48127_4474_1_415 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_4474_1_404

omit g in
@[reducible] noncomputable def ec48127_4474_1_417 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_4474_1_408

omit g in
@[reducible] noncomputable def ec48127_4474_1_428 :
    Nat :=
  Nat.add ec48127_4474_1_307 ec48127_4474_1_315

omit g in
@[reducible] noncomputable def ec48127_4474_1_430 :
    Nat :=
  ec48127_4474_1_17 ec48127_4474_1_428

omit g in
theorem ec48127_4474_1_431 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec48127_4474_1_330) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec48127_4474_1_330 Bool.false (nat_lit 10000000000) (nat_lit 1) ec48127_4474_1_294

omit g in
@[reducible] noncomputable def ec48127_4474_1_461 :
    Nat :=
  Nat.add ec48127_4474_1_335 ec48127_4474_1_341

omit g in
@[reducible] noncomputable def ec48127_4474_1_462 :
    Nat :=
  Nat.add ec48127_4474_1_358 ec48127_4474_1_318

omit g in
@[reducible] noncomputable def ec48127_4474_1_463 :
    Nat :=
  Nat.add ec48127_4474_1_359 ec48127_4474_1_331

omit g in
@[reducible] noncomputable def ec48127_4474_1_465 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_463

omit g in
@[reducible] noncomputable def ec48127_4474_1_466 :
    Nat :=
  Nat.add ec48127_4474_1_340 ec48127_4474_1_364

omit g in
@[reducible] noncomputable def ec48127_4474_1_467 :
    Nat :=
  Nat.add ec48127_4474_1_317 ec48127_4474_1_371

omit g in
@[reducible] noncomputable def ec48127_4474_1_476 :
    Nat :=
  Nat.add ec48127_4474_1_362 ec48127_4474_1_349

omit g in
@[reducible] noncomputable def ec48127_4474_1_478 :
    Nat :=
  Nat.add ec48127_4474_1_313 ec48127_4474_1_380

omit g in
@[reducible] noncomputable def ec48127_4474_1_479 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_467

omit g in
@[reducible] noncomputable def ec48127_4474_1_480 :
    Nat :=
  Nat.add ec48127_4474_1_367 ec48127_4474_1_349

omit g in
@[reducible] noncomputable def ec48127_4474_1_481 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_476

omit g in
@[reducible] noncomputable def ec48127_4474_1_482 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec48127_4474_1_478

omit g in
@[reducible] noncomputable def ec48127_4474_1_483 :
    Nat :=
  ec48127_4474_1_7 ec48127_4474_1_480

omit g in
@[reducible] noncomputable def ec48127_4474_1_493 :
    Nat :=
  Nat.add ec48127_4474_1_323 ec48127_4474_1_415

omit g in
@[reducible] noncomputable def ec48127_4474_1_495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec48127_4474_1_493

omit g in
@[reducible] noncomputable def ec48127_4474_1_496 :
    Nat :=
  Nat.add ec48127_4474_1_375 ec48127_4474_1_366

omit g in
@[reducible] noncomputable def ec48127_4474_1_501 :
    Nat :=
  ec48127_4474_1_7 ec48127_4474_1_496

omit g in
@[reducible] noncomputable def ec48127_4474_1_502 :
    Nat :=
  Nat.add ec48127_4474_1_327 ec48127_4474_1_430

omit g in
@[reducible] noncomputable def ec48127_4474_1_504 :
    Nat :=
  Nat.add ec48127_4474_1_386 ec48127_4474_1_391

omit g in
@[reducible] noncomputable def ec48127_4474_1_505 :
    Nat :=
  Nat.add ec48127_4474_1_461 ec48127_4474_1_322

omit g in
@[reducible] noncomputable def ec48127_4474_1_506 :
    Nat :=
  Nat.add ec48127_4474_1_417 ec48127_4474_1_385

omit g in
@[reducible] noncomputable def ec48127_4474_1_508 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_505

omit g in
@[reducible] noncomputable def ec48127_4474_1_509 :
    Nat :=
  ec48127_4474_1_7 ec48127_4474_1_506

omit g in
@[reducible] noncomputable def ec48127_4474_1_510 :
    Nat :=
  Nat.add ec48127_4474_1_357 ec48127_4474_1_466

omit g in
@[reducible] noncomputable def ec48127_4474_1_511 :
    Nat :=
  Nat.add ec48127_4474_1_372 ec48127_4474_1_462

omit g in
@[reducible] noncomputable def ec48127_4474_1_513 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_510

omit g in
@[reducible] noncomputable def ec48127_4474_1_514 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_511

omit g in
@[reducible] noncomputable def ec48127_4474_1_520 :
    Nat :=
  Nat.add ec48127_4474_1_504 ec48127_4474_1_376

omit g in
@[reducible] noncomputable def ec48127_4474_1_521 :
    Nat :=
  ec48127_4474_1_7 ec48127_4474_1_520

omit g in
@[reducible] noncomputable def ec48127_4474_1_525 :
    Nat :=
  Nat.add ec48127_4474_1_465 ec48127_4474_1_501

omit g in
@[reducible] noncomputable def ec48127_4474_1_526 :
    Nat :=
  Nat.add ec48127_4474_1_495 ec48127_4474_1_483

omit g in
@[reducible] noncomputable def ec48127_4474_1_527 :
    Nat :=
  Nat.add ec48127_4474_1_481 ec48127_4474_1_502

omit g in
@[reducible] noncomputable def ec48127_4474_1_531 :
    Nat :=
  Nat.add ec48127_4474_1_479 ec48127_4474_1_508

omit g in
@[reducible] noncomputable def ec48127_4474_1_541 :
    Nat :=
  Nat.add ec48127_4474_1_521 ec48127_4474_1_482

omit g in
@[reducible] noncomputable def ec48127_4474_1_542 :
    Nat :=
  Nat.add ec48127_4474_1_513 ec48127_4474_1_514

omit g in
@[reducible] noncomputable def ec48127_4474_1_548 :
    Nat :=
  Nat.add ec48127_4474_1_509 ec48127_4474_1_526

omit g in
@[reducible] noncomputable def ec48127_4474_1_578 :
    Nat :=
  Nat.add ec48127_4474_1_525 ec48127_4474_1_541

omit g in
@[reducible] noncomputable def ec48127_4474_1_580 :
    Nat :=
  Nat.add ec48127_4474_1_531 ec48127_4474_1_542

omit g in
@[reducible] noncomputable def ec48127_4474_1_582 :
    Nat :=
  Nat.add ec48127_4474_1_527 ec48127_4474_1_578

omit g in
@[reducible] noncomputable def ec48127_4474_1_583 :
    Nat :=
  Nat.add ec48127_4474_1_548 ec48127_4474_1_580

omit g in
@[reducible] noncomputable def ec48127_4810_1_13 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit g in
@[reducible] noncomputable def ec48127_4810_1_21 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

omit g in
@[reducible] noncomputable def ec48127_4810_1_25 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_40 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_4810_1_9 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_54 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_4810_1_23 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_137 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_4810_1_109 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit g in
@[reducible] noncomputable def ec48127_4810_1_216 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_4810_1_203 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_2 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit g in
@[reducible] noncomputable def ec48127_5092_1_17 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

omit g in
@[reducible] noncomputable def ec48127_5092_1_38 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_59 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_5092_1_30 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_63 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_5092_1_17 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_76 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_5092_1_2 B)

omit g in
@[reducible] noncomputable def ec48127_5092_1_81 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_38 K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_5092_1_41

omit g in
@[reducible] noncomputable def ec48127_5092_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec48127_5092_1_42

omit g in
@[reducible] noncomputable def ec48127_5092_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_5092_1_44

omit g in
@[reducible] noncomputable def ec48127_5092_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_5092_1_41

omit g in
@[reducible] noncomputable def ec48127_5092_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec48127_5092_1_45

omit g in
@[reducible] noncomputable def ec48127_5092_1_113 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_17 K) (ec48127_5092_1_2 B)

omit g in
@[reducible] noncomputable def ec48127_5092_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 42949672891279474687) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 655359998951424) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 42949672891279474688) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1954304) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec48127_5092_1_84

omit g in
theorem ec48127_5092_1_210 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec48127_5092_1_154 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec48127_5092_1_154 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48127_5092_1_154

omit g in
@[reducible] noncomputable def ec48127_5092_1_216 :
    Real → Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_198 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_262 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_5092_1_198 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_270 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp K) ec48127_5092_1_136

omit g in
@[reducible] noncomputable def ec48127_5092_1_308 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec48127_5092_1_262 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_349 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_5092_1_216 B K ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_384 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec48127_5092_1_78 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit g in
@[reducible] noncomputable def ec48127_5092_1_391 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_5092_1_384

omit g in
@[reducible] noncomputable def ec48127_5092_1_394 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_5092_1_384

omit g in
@[reducible] noncomputable def ec48127_5092_1_396 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48127_5092_1_384

omit g in
@[reducible] noncomputable def ec48127_5092_1_400 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_5092_1_384

omit g in
@[reducible] noncomputable def ec48127_5092_1_403 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_5092_1_387 B K)

omit g in
theorem ec48127_5092_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec48127_5092_1_374 ec48127_5092_1_61) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec48127_5092_1_61) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec48127_5092_1_61) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec48127_5092_1_374 ec48127_5092_1_61 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
@[reducible] noncomputable def ec48127_5092_1_450 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_5092_1_133 ec48127_5092_1_396

omit g in
@[reducible] noncomputable def ec48127_5092_1_499 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_5092_1_477

omit g in
@[reducible] noncomputable def ec48127_5092_1_509 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_5092_1_499

omit g in
theorem ec48127_5092_1_675 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48127_5092_1_477) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec48127_5092_1_84)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48127_5092_1_477 ec48127_5092_1_84 Bool.false (nat_lit 10000000000) (nat_lit 0) ec48127_5092_1_429

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end


