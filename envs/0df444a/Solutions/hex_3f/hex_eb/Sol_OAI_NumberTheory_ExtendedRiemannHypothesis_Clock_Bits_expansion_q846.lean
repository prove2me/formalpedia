-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.expansion_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:40:02.951686+00:00
-- url     : https://prove2.me/submissions/1b2c812b-eacb-4b33-8a82-6c8d2ecf4d16

import Lean
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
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
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_84.hex_c3.Def_OAIQ846ER018
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma map {S : Type*} [Semiring S] (hx : WidthLE x h) (f : R →+* S) :
    WidthLE (f x) h :=
  fun σ => hx (σ.comp f)

end Semiring

end WidthLE

open NumberField

variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}

/-- A map from the ring of integers into `ℂ` extends to the number field. -/
lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩

lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Coord
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

variable (K : Type*) [Field K] [NumberField K]

variable {K}

private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _

private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le

variable {h : ℝ}

private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx

lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i

variable {x : 𝓞 K}

/-- The cost from widths to integral coordinates. -/
lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i

/-- The cost from integral coordinates to widths. -/
lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

section Natural
variable (m n : ℕ)

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h
theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Expansion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

/-! Fixed-length signed integer binary expansion via
`finFunctionFinEquiv`. We expand positive and negative parts separately.
-/

private theorem sum_digit {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ i : Fin n, ((digit n x i).val : ℤ) * 2 ^ i.val = x := by
  have h : ∑ i : Fin n, (digit n x i).val * 2 ^ i.val = x := by
    rw [← finFunctionFinEquiv_apply, digit, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hx
  exact_mod_cast h

private theorem coeff_abs {n : ℕ} (i : Bool × Fin n) : |coeff i| ≤ 2 ^ n := by
  have h : |coeff i| = 2 ^ i.2.val := by
    unfold coeff
    split <;> simp
  rw [h]
  exact pow_le_pow_right₀ (by norm_num) i.2.isLt.le

private theorem sum_signedDigit {n : ℕ} (x : ℤ) (hx : |x| < 2 ^ n) :
    ∑ i : Bool × Fin n, ((signedDigit x i).val : ℤ) * coeff i = x := by
  rw [abs_lt] at hx
  have hp : x.toNat < 2 ^ n := by
    have : (x.toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  have hn : (-x).toNat < 2 ^ n := by
    have : ((-x).toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [signedDigit, coeff, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib,
    sum_digit hp, sum_digit hn]
  omega

open Module

private theorem sum_signedDigit_basis {I R : Type*} [Fintype I] [CommRing R]
    (b : Basis I ℤ R) (n : ℕ) (x : R) (hx : ∀ i, |b.repr x i| < 2 ^ n) :
    (∑ i : I × Bool × Fin n, coeff i.2 * b i.1 *
      (signedDigit (b.repr x i.1) i.2).val) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [← sum_signedDigit _ (hx i)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

open NumberField Filter Real

section

private theorem ec55528_3449_1_31 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec55528_3449_1_16 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec55528_3449_1_16

private theorem ec55528_3449_1_35 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec55528_3449_1_45 :
    @Filter.Tendsto Nat Nat (fun (x : Nat) ↦ x) ec55528_3449_1_16 ec55528_3449_1_16 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto Nat ec55528_3449_1_16

private theorem ec55528_3449_1_74 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec55528_3449_1_36) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec55528_3449_1_36 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec55528_3449_1_36 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec55528_3449_1_36

private theorem ec55528_3449_1_78 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec55528_3449_1_36), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec55528_3449_1_36 s ec55528_3449_1_36 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec55528_3449_1_36

private theorem ec55528_3449_1_79 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec55528_3449_1_36) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec55528_3449_1_36 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec55528_3449_1_36 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec55528_3449_1_36 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec55528_3449_1_36 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec55528_3449_1_36

private theorem ec55528_3449_1_84 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec55528_3449_1_36) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec55528_3449_1_36 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec55528_3449_1_36 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec55528_3449_1_36

private theorem ec55528_3449_1_87 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec55528_3449_1_39) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec55528_3449_1_39

private theorem ec55528_3449_1_89 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec55528_3449_1_39) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec55528_3449_1_39

private theorem ec55528_3449_1_91 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec55528_3449_1_39) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec55528_3449_1_39 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec55528_3449_1_39

private theorem ec55528_3449_1_92 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec55528_3449_1_39) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec55528_3449_1_39

private theorem ec55528_3449_1_93 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec55528_3449_1_36) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec55528_3449_1_36 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec55528_3449_1_36 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec55528_3449_1_36

private theorem ec55528_3449_1_95 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec55528_3449_1_39), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 s ec55528_3449_1_39 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec55528_3449_1_39

private theorem ec55528_3449_1_116 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec55528_3449_1_106 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec55528_3449_1_106 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec55528_3449_1_106

private theorem ec55528_3449_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec55528_3449_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec55528_3449_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec55528_3449_1_72 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec55528_3449_1_72

private theorem ec55528_3449_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec55528_3449_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec55528_3449_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec55528_3449_1_72 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec55528_3449_1_72

private theorem ec55528_3449_1_135 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec55528_3449_1_72) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec55528_3449_1_72 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec55528_3449_1_72 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec55528_3449_1_72 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec55528_3449_1_72 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec55528_3449_1_72

private theorem ec55528_3449_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec55528_3449_1_72) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec55528_3449_1_72 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec55528_3449_1_72 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec55528_3449_1_72

private theorem ec55528_3449_1_137 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec55528_3449_1_72), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec55528_3449_1_72 s ec55528_3449_1_72 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec55528_3449_1_72

private theorem ec55528_3449_1_235 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec55528_3449_1_220

private theorem ec55528_3449_1_236 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec55528_3449_1_220

private theorem ec55528_3449_1_238 :
    @Eq Real ec55528_3449_1_220 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec55528_3449_1_220

private theorem ec55528_3449_1_239 :
    ∀ (y a b c : Real), @Eq Real ec55528_3449_1_220 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec55528_3449_1_220

private theorem ec55528_3449_1_275 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_63 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 ec55528_3449_1_63) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec55528_3449_1_220 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec55528_3449_1_220 ec55528_3449_1_63

private theorem ec55528_3449_1_292 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec55528_3449_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec55528_3449_1_63)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec55528_3449_1_214 ec55528_3449_1_63 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec55528_3449_1_351 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 ec55528_3449_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39 ec55528_3449_1_307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_39 d) :=
  ec55528_3449_1_92 ec55528_3449_1_307

private theorem ec55528_3449_1_353 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 ec55528_3449_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39 ec55528_3449_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_39 d) :=
  ec55528_3449_1_89 ec55528_3449_1_307

private theorem ec55528_3449_1_354 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 ec55528_3449_1_307 ec55528_3449_1_39 ec55528_3449_1_307 :=
  ec55528_3449_1_95 ec55528_3449_1_307

private theorem ec55528_3449_1_367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317

private theorem ec55528_3449_1_369 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317

private theorem ec55528_3449_1_370 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321

private theorem ec55528_3449_1_373 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318

private theorem ec55528_3449_1_374 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318 ec55528_3449_1_46 ec55528_3449_1_318 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318

private theorem ec55528_3449_1_375 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318

private theorem ec55528_3449_1_376 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317 ec55528_3449_1_42 ec55528_3449_1_317 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317

private theorem ec55528_3449_1_377 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321

private theorem ec55528_3449_1_381 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321 ec55528_3449_1_33 ec55528_3449_1_321 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321

private theorem ec55528_3449_1_382 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_380 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec55528_3449_1_380 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec55528_3449_1_380

private theorem ec55528_3449_1_389 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec55528_3449_1_380 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec55528_3449_1_380 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec55528_3449_1_380

private theorem ec55528_3449_1_390 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec55528_3449_1_380

private theorem ec55528_3449_1_392 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_378 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec55528_3449_1_378

private theorem ec55528_3449_1_393 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec55528_3449_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec55528_3449_1_378

private theorem ec55528_3449_1_459 :
    @LE.le Real Real.instLE ec55528_3449_1_99 ec55528_3449_1_214 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec55528_3449_1_214 ec55528_3449_1_99 ec55528_3449_1_292

private theorem ec55528_3449_1_576 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec55528_3449_1_39 ec55528_3449_1_307 ec55528_3449_1_21 ec55528_3449_1_150 :=
  ec55528_3449_1_87 ec55528_3449_1_307 ec55528_3449_1_21 ec55528_3449_1_214 ec55528_3449_1_150 ec55528_3449_1_354

private theorem ec55528_3449_1_588 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321 ec55528_3449_1_2 ec55528_3449_1_160 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321 ec55528_3449_1_2 ec55528_3449_1_220 ec55528_3449_1_160 ec55528_3449_1_381

private theorem ec55528_3449_1_589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317 ec55528_3449_1_25 ec55528_3449_1_159 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317 ec55528_3449_1_25 ec55528_3449_1_220 ec55528_3449_1_159 ec55528_3449_1_376

private theorem ec55528_3449_1_590 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318 ec55528_3449_1_17 ec55528_3449_1_149 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318 ec55528_3449_1_17 ec55528_3449_1_220 ec55528_3449_1_149 ec55528_3449_1_374

private theorem ec55528_3449_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318) ec55528_3449_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_46 (nat_lit 1)) :=
  ec55528_3449_1_375 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec55528_3449_1_590

private theorem ec55528_3449_1_687 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_220 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321 (Nat.add ec55528_3449_1_171 ec55528_3449_1_233) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_220 (nat_lit 0) (ec55528_3449_1_57 ec55528_3449_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec55528_3449_1_372) (ec55528_3449_1_370 ec55528_3449_1_2 ec55528_3449_1_220 ec55528_3449_1_160 ec55528_3449_1_381) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec55528_3449_1_372 ec55528_3449_1_171 ec55528_3449_1_233 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec55528_3449_1_372 ec55528_3449_1_133 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec55528_3449_1_372 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec55528_3449_1_372) (ec55528_3449_1_377 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec55528_3449_1_588) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec55528_3449_1_372 ec55528_3449_1_101 ec55528_3449_1_251 ec55528_3449_1_120 ec55528_3449_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec55528_3449_1_372 ec55528_3449_1_63 ec55528_3449_1_65 (nat_lit 69) (ec55528_3449_1_370 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec55528_3449_1_588)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec55528_3449_1_372 ec55528_3449_1_220 ec55528_3449_1_140 (nat_lit 100) (ec55528_3449_1_377 ec55528_3449_1_2 ec55528_3449_1_220 ec55528_3449_1_160 ec55528_3449_1_381)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec55528_3449_1_691 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec55528_3449_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec55528_3449_1_220) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) ec55528_3449_1_63 ec55528_3449_1_220 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318 (Nat.add ec55528_3449_1_259 ec55528_3449_1_176) ec55528_3449_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec55528_3449_1_220) ec55528_3449_1_73 (Nat.mul (nat_lit 2) ec55528_3449_1_138) ec55528_3449_1_629 (ec55528_3449_1_390 ec55528_3449_1_220 ec55528_3449_1_138 (nat_lit 2) (ec55528_3449_1_373 ec55528_3449_1_17 ec55528_3449_1_220 ec55528_3449_1_149 ec55528_3449_1_374)) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec55528_3449_1_380 ec55528_3449_1_259 ec55528_3449_1_176 Bool.true Bool.true (ec55528_3449_1_389 ec55528_3449_1_223 Bool.true (nat_lit 1) (ec55528_3449_1_382 ec55528_3449_1_101 ec55528_3449_1_251 ec55528_3449_1_142 ec55528_3449_1_151 (ec55528_3449_1_390 ec55528_3449_1_63 ec55528_3449_1_64 (nat_lit 69) (ec55528_3449_1_373 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec55528_3449_1_590)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec55528_3449_1_380 ec55528_3449_1_220 ec55528_3449_1_113 (nat_lit 100) (ec55528_3449_1_375 ec55528_3449_1_17 ec55528_3449_1_220 ec55528_3449_1_149 ec55528_3449_1_374)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec55528_3449_1_389 ec55528_3449_1_117 Bool.true (nat_lit 37) (ec55528_3449_1_382 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec55528_3449_1_380) ec55528_3449_1_629 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

set_option maxRecDepth 4000000 in
/-- Existence of uniform bit expansions in any number field. -/
theorem expansion_q846_oai (K : Type) [Field K] [NumberField K] :
    ∀ᶠ B in atTop, Nonempty (Expansion K B) := by
  classical
  let I := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Basis I ℤ (𝓞 K) := RingOfIntegers.basis K
  let C := widthCoordCost K
  have h : ∀ᶠ B : ℕ in atTop, exp (B + C) < 2 ^ (4 * B) ∧
      Fintype.card I * (2 * (4 * B)) ≤ B ^ 3 ∧
      2 ^ (4 * B) ≤ exp ((B : ℝ) ^ 2 - C) := by
    exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := @NumberField.instCommRingRingOfIntegers K ec_h0;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) C;
let cse_3 := ec55528_3449_1_237 cse_1;
let cse_4 := ec55528_3449_1_123 cse_3;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope cse_1 ec55528_3449_1_266;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft cse_4;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight cse_4;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex cse_4;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false cse_4;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false cse_4;
let cse_11 := @CommRing.toRing (@NumberField.RingOfIntegers K ec_h0) cse_0;
let cse_12 := ec55528_3449_1_83 cse_4 ec55528_3449_1_305;
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_4;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs cse_4 (nat_lit 1048576);
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec55528_3449_1_281 cse_5;
let cse_16 := ec55528_3449_1_44 cse_4 ec55528_3449_1_153;
let cse_17 := ec55528_3449_1_96 cse_16;
let cse_18 := ec55528_3449_1_121 cse_12;
let cse_19 := ec55528_3449_1_111 cse_12;
let cse_20 := ec55528_3449_1_137 cse_12;
let cse_21 := ec55528_3449_1_78 cse_16;
let cse_22 := ec55528_3449_1_84 cse_16;
let cse_23 := ec55528_3449_1_136 cse_12;
let cse_24 := ec55528_3449_1_122 cse_12;
let cse_25 := ec55528_3449_1_74 cse_16;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex cse_15;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false cse_4 (nat_lit 3);
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft cse_15;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight cse_15;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs cse_15 (nat_lit 1048576);
let cse_31 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_68 cse_4 ec55528_3449_1_422;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false cse_15;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_19;
let cse_34 := ec55528_3449_1_44 cse_15 ec55528_3449_1_153;
let cse_35 := ec55528_3449_1_83 cse_15 ec55528_3449_1_305;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_19;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false cse_15;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_15;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false cse_15 (nat_lit 3);
let cse_40 := ec55528_3449_1_137 cse_35;
let cse_41 := ec55528_3449_1_136 cse_35;
let cse_42 := ec55528_3449_1_84 cse_34;
let cse_43 := ec55528_3449_1_74 cse_34;
let cse_44 := ec55528_3449_1_78 cse_34;
let cse_45 := ec55528_3449_1_111 cse_35;
let cse_46 := ec55528_3449_1_96 cse_34;
let cse_47 := ec55528_3449_1_121 cse_35;
let cse_48 := ec55528_3449_1_122 cse_35;
let cse_49 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_77 cse_15 ec55528_3449_1_423;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_45;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_45;
let cse_52 := @Ring.toAddCommGroup (@NumberField.RingOfIntegers K ec_h0) cse_11;
let cse_53 := fun (i : Nat) ↦ cse_27 (ec55528_3449_1_18 i);
let cse_54 := fun (i : Nat) ↦ cse_39 (ec55528_3449_1_18 i);
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false cse_4 (nat_lit 3) Nat ec55528_3449_1_16 (fun (x : Nat) ↦ x) ec55528_3449_1_45;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false cse_15 (nat_lit 3) Nat ec55528_3449_1_16 (fun (x : Nat) ↦ x) ec55528_3449_1_45;
let cse_57 := cse_7 ec55528_3449_1_109 cse_3 cse_8;
let cse_58 := cse_29 ec55528_3449_1_281 cse_5 cse_26;
let cse_59 := cse_28 ec55528_3449_1_281 cse_5 cse_26;
let cse_60 := ec55528_3449_1_93 cse_16 ec55528_3449_1_9 cse_4 ec55528_3449_1_153 cse_21;
let cse_61 := cse_18 ec55528_3449_1_50 cse_4 ec55528_3449_1_305 cse_20;
let cse_62 := cse_47 ec55528_3449_1_50 cse_15 ec55528_3449_1_305 cse_40;
let cse_63 := ec55528_3449_1_93 cse_34 ec55528_3449_1_9 cse_15 ec55528_3449_1_153 cse_44;
let cse_64 := cse_18 ec55528_3449_1_26 ec55528_3449_1_214 ec55528_3449_1_154 cse_61;
let cse_65 := cse_47 ec55528_3449_1_26 ec55528_3449_1_214 ec55528_3449_1_154 cse_62;
let cse_66 := @Fintype.card I (@Module.Free.ChooseBasisIndex.fintype Int (@NumberField.RingOfIntegers K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid (@NumberField.RingOfIntegers K ec_h0) (@CommSemiring.toSemiring (@NumberField.RingOfIntegers K ec_h0) (@CommRing.toCommSemiring (@NumberField.RingOfIntegers K ec_h0) cse_0))) (@AddCommGroup.toIntModule (@NumberField.RingOfIntegers K ec_h0) cse_52) (@NumberField.RingOfIntegers.instFreeInt K ec_h0 ec_h1) (@AddMonoid.FG.to_moduleFinite_int (@NumberField.RingOfIntegers K ec_h0) cse_52 (@AddMonoid.fg_of_addGroup_fg (@NumberField.RingOfIntegers K ec_h0) (@AddGroupWithOne.toAddGroup (@NumberField.RingOfIntegers K ec_h0) (@Ring.toAddGroupWithOne (@NumberField.RingOfIntegers K ec_h0) cse_11)) (@NumberField.RingOfIntegers.instFG K ec_h0 ec_h1))));
let cse_67 := ec55528_3449_1_80 cse_66;
let cse_68 := ec55528_3449_1_18 cse_66;
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist cse_68;
let cse_70 := ec55528_3449_1_76 cse_68;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true cse_68;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_68;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) cse_72;
let cse_74 := ec55528_3449_1_237 cse_73;
let cse_75 := ec55528_3449_1_123 cse_74;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft cse_75;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex cse_75;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight cse_75;
let cse_79 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true cse_75;
let cse_80 := ec55528_3449_1_44 cse_75 ec55528_3449_1_153;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_75;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs cse_75 (nat_lit 1048576);
let cse_83 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true cse_75;
let cse_84 := ec55528_3449_1_78 cse_80;
let cse_85 := ec55528_3449_1_74 cse_80;
let cse_86 := ec55528_3449_1_96 cse_80;
let cse_87 := ec55528_3449_1_84 cse_80;
let cse_88 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true cse_75 (nat_lit 3);
let cse_89 := fun (i : Nat) ↦ cse_88 (ec55528_3449_1_18 i);
let cse_90 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true cse_75 (nat_lit 3) Nat ec55528_3449_1_16 (fun (x : Nat) ↦ x) ec55528_3449_1_45;
let cse_91 := ec55528_3449_1_145 (ec55528_3449_1_38 (ec55528_3449_1_38 (ec55528_3449_1_38 (ec55528_3449_1_38 (ec55528_3449_1_51 cse_53 cse_55) (ec55528_3449_1_51 cse_89 cse_90)) (ec55528_3449_1_38 (ec55528_3449_1_51 cse_54 cse_56) ec55528_3449_1_43)) ec55528_3449_1_308) (ec55528_3449_1_38 ec55528_3449_1_308 ec55528_3449_1_308));
let cse_92 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_4 (ec55528_3449_1_79 cse_16 ec55528_3449_1_293 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_4 (nat_lit 0) ec55528_3449_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_17) (cse_22 ec55528_3449_1_9 cse_4 ec55528_3449_1_153 cse_21) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_17 ec55528_3449_1_174 ec55528_3449_1_213 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_17 ec55528_3449_1_129 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_17 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_17) (cse_25 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) cse_60) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_17 ec55528_3449_1_100 cse_4 ec55528_3449_1_118 ec55528_3449_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_17 ec55528_3449_1_63 ec55528_3449_1_69 (nat_lit 1048576) (cse_22 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) cse_60)) (cse_25 ec55528_3449_1_9 cse_4 ec55528_3449_1_153 cse_21) (cse_14 ec55528_3449_1_63 (cse_6 ec55528_3449_1_109 cse_3 cse_8)).1)));
let cse_93 := cse_78 ec55528_3449_1_109 cse_74 cse_77;
let cse_94 := ec55528_3449_1_93 cse_80 ec55528_3449_1_9 cse_75 ec55528_3449_1_153 cse_84;
let cse_95 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_15 (ec55528_3449_1_79 cse_34 ec55528_3449_1_293 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_15 (nat_lit 0) ec55528_3449_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_46) (cse_42 ec55528_3449_1_9 cse_15 ec55528_3449_1_153 cse_44) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_46 ec55528_3449_1_174 ec55528_3449_1_213 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_46 ec55528_3449_1_129 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_46 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_46) (cse_43 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) cse_63) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_46 ec55528_3449_1_100 cse_15 ec55528_3449_1_118 ec55528_3449_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_46 ec55528_3449_1_63 ec55528_3449_1_69 (nat_lit 1048576) (cse_42 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) cse_63)) (cse_43 ec55528_3449_1_9 cse_15 ec55528_3449_1_153 cse_44) (cse_30 ec55528_3449_1_63 (cse_28 ec55528_3449_1_109 ec55528_3449_1_228 cse_59)).1)));
let cse_96 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_75 (ec55528_3449_1_79 cse_80 ec55528_3449_1_293 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_75 (nat_lit 0) ec55528_3449_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_86) (cse_87 ec55528_3449_1_9 cse_75 ec55528_3449_1_153 cse_84) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_86 ec55528_3449_1_174 ec55528_3449_1_213 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_86 ec55528_3449_1_129 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_86 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_86) (cse_85 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) cse_94) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_86 ec55528_3449_1_100 cse_75 ec55528_3449_1_118 ec55528_3449_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_86 ec55528_3449_1_63 ec55528_3449_1_69 (nat_lit 1048576) (cse_87 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) cse_94)) (cse_85 ec55528_3449_1_9 cse_75 ec55528_3449_1_153 cse_84) (cse_82 ec55528_3449_1_63 (cse_76 ec55528_3449_1_109 cse_74 cse_77)).1)));
@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec55528_3449_1_16
  (fun (B : Nat) ↦
    let cse_0 := ec55528_3449_1_285 (ec55528_3449_1_172 B);
    And (ec55528_3449_1_13 (Real.exp (ec55528_3449_1_86 (ec55528_3449_1_18 B) C)) cse_0) (And (ec55528_3449_1_24 (cse_67 (ec55528_3449_1_177 (ec55528_3449_1_172 B))) (ec55528_3449_1_178 B ec55528_3449_1_34)) (ec55528_3449_1_22 cse_0 (Real.exp (ec55528_3449_1_94 (ec55528_3449_1_173 (ec55528_3449_1_18 B) ec55528_3449_1_41) C)))))
  cse_91 fun (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec55528_3449_1_16 cse_91 i) ↦
  let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow i ec55528_3449_1_34;
  let cse_1_1 := ec55528_3449_1_274 (ec55528_3449_1_18 i);
  let cse_2_1 := ec55528_3449_1_18 (ec55528_3449_1_172 i);
  let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec55528_3449_1_32 i;
  let cse_4_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec55528_3449_1_18 i);
  let cse_5 := ec55528_3449_1_76 (ec55528_3449_1_18 i);
  let cse_6_1 := ec55528_3449_1_285 (ec55528_3449_1_172 i);
  let cse_7_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec55528_3449_1_18 i);
  let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec55528_3449_1_18 i);
  let cse_9_1 := ec55528_3449_1_178 i ec55528_3449_1_34;
  let cse_10_1 := ec55528_3449_1_177 (ec55528_3449_1_172 i);
  let cse_11 := genericMarker.1.2.1.1;
  let cse_12_1 := ec55528_3449_1_173 (ec55528_3449_1_18 i);
  let cse_13_1 := cse_11.1;
  let cse_14_1 := cse_12_1 ec55528_3449_1_41;
  let cse_15_1 := ec55528_3449_1_76 ec55528_3449_1_104 (ec55528_3449_1_18 i);
  let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single cse_2_1;
  let cse_17 := ec55528_3449_1_18 cse_10_1;
  let cse_18 := cse_12_1 ec55528_3449_1_34;
  let cse_19_1 := ec55528_3449_1_18 cse_9_1;
  let cse_20_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec55528_3449_1_41 (ec55528_3449_1_172 i);
  let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec55528_3449_1_18 i);
  let cse_22 := cse_70 cse_2_1;
  let cse_23_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec55528_3449_1_18 i);
  let cse_24_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (ec55528_3449_1_18 i);
  let cse_25 := ec55528_3449_1_86 (ec55528_3449_1_18 i) C;
  let cse_26 := cse_67 cse_10_1;
  let cse_27_1 := cse_5 ec55528_3449_1_63;
  let cse_28_1 := ec55528_3449_1_76 cse_2_1;
  let cse_29_1 := ec55528_3449_1_76 ec55528_3449_1_105 cse_2_1;
  let cse_30_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) cse_1_1;
  let cse_31_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false ec55528_3449_1_220 (ec55528_3449_1_18 i);
  let cse_32_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul cse_66 cse_10_1;
  let cse_33_1 := ec55528_3449_1_257 cse_21;
  let cse_34 := cse_70 cse_17;
  let cse_35_1 := ec55528_3449_1_18 cse_26;
  let cse_36_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right cse_27_1;
  let cse_37_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_1_1 ec55528_3449_1_100;
  let cse_38_1 := cse_28_1 ec55528_3449_1_220;
  let cse_39_1 := ec55528_3449_1_274 cse_27_1;
  let cse_40_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_1_1;
  let cse_41_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_2_1;
  let cse_42 := Real.exp cse_25;
  let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_6_1;
  let cse_44 := ec55528_3449_1_274 cse_15_1;
  let cse_45_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_23_1;
  let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_1_1;
  let cse_47 := cse_28_1 ec55528_3449_1_63;
  let cse_48_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec55528_3449_1_214 (ec55528_3449_1_172 i)).2;
  let cse_49_1 := ec55528_3449_1_94 cse_14_1 C;
  let cse_50_1 := cse_70 cse_29_1;
  let cse_51_1 := ec55528_3449_1_274 cse_47;
  let cse_52 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_15_1;
  let cse_53_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_21;
  let cse_54_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_17;
  let cse_55_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_14_1;
  let cse_56_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_44;
  let cse_57_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_22;
  let cse_58_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_23_1;
  let cse_59_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_19_1;
  let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_21 ec55528_3449_1_100;
  let cse_61_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_18;
  let cse_62_1 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_141 (ec55528_3449_1_18 i) cse_31;
  let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_21;
  let cse_64_1 := cse_31_1.1 ec55528_3449_1_687;
  let cse_65_1 := cse_48_1.2.1;
  let cse_66_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false cse_21).2.1;
  let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_35_1;
  let cse_68_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_42;
  let cse_69_1 := Real.exp cse_49_1;
  let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false cse_49_1;
  let cse_71_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_29_1;
  let cse_72_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_34;
  let cse_73_1 := cse_31_1.2.2.2.2;
  let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_50_1;
  let cse_75_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_40_1;
  let cse_76_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_53_1;
  let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_53_1 ec55528_3449_1_100;
  let cse_78_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_53_1 ec55528_3449_1_103;
  let cse_79_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_53_1;
  let cse_80 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_112 cse_21 cse_49;
  let cse_81_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_53_1;
  let cse_82_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_58_1;
  let cse_83_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec55528_3449_1_18 i) ec55528_3449_1_41 ((by decide +kernel))).2;
  let cse_84 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec55528_3449_1_18 i) ec55528_3449_1_34 ((by decide +kernel))).2;
  let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_69_1;
  let cse_86 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false cse_53_1).2.1;
  let cse_87 := ec55528_3449_1_19 cse_50_1 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
  let cse_88_1 := ec55528_3449_1_35 (nat_lit 64) cse_53_1 ec55528_3449_1_63;
  let cse_89_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec55528_3449_1_104 (ec55528_3449_1_18 i) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec55528_3449_1_32);
  let cse_90_1 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_147 cse_59_1 ec55528_3449_1_534;
  let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec55528_3449_1_105 cse_2_1 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec55528_3449_1_41);
  let cse_92_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_76_1;
  let cse_93_1 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) ec55528_3449_1_81 cse_55_1 ec55528_3449_1_487;
  let cse_94 := cse_73_1.2.2.2.2.2.2.1;
  let cse_95_1 := @id (cse_88 (ec55528_3449_1_18 i)) (@ec55528_3449_1_31 cse_89 cse_90 i cse_13_1.2);
  let cse_96_1 := @id (cse_39 (ec55528_3449_1_18 i)) (@ec55528_3449_1_31 cse_54 cse_56 i cse_11.2.1);
  let cse_97 := @id (cse_27 (ec55528_3449_1_18 i)) (@ec55528_3449_1_31 cse_53 cse_55 i cse_13_1.1);
  let cse_98 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec55528_3449_1_90 cse_76_1 ec55528_3449_1_421;
  let cse_99 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_155 cse_21 cse_62_1;
  let cse_100 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) ec55528_3449_1_114 cse_15 cse_93_1;
  let cse_101 := ec55528_3449_1_47 cse_22 cse_87;
  let cse_102 := ec55528_3449_1_89 cse_101;
  let cse_103 := ec55528_3449_1_95 cse_101;
  let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec55528_3449_1_126 cse_98;
  let cse_105 := ec55528_3449_1_92 cse_101;
  let cse_106 := ec55528_3449_1_88 cse_101;
  let cse_107 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec55528_3449_1_126 cse_98;
  let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec55528_3449_1_126 cse_98;
  let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec55528_3449_1_126 cse_98;
  let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec55528_3449_1_126 cse_98;
  let cse_111 := cse_10 (nat_lit 2) (ec55528_3449_1_18 i) cse_97;
  let cse_112 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_104;
  let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_104;
  let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_104;
  let cse_115 := cse_83 (nat_lit 2) (ec55528_3449_1_18 i) cse_95_1;
  let cse_116 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_104;
  let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_104;
  let cse_118 := cse_37 (nat_lit 2) (ec55528_3449_1_18 i) cse_96_1;
  let cse_119 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_156 cse_53_1 cse_80;
  let cse_120 := OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_53_1 ec55528_3449_1_103) cse_76_1 ec55528_3449_1_294;
  let cse_121 := cse_114 ec55528_3449_1_290 Bool.true (nat_lit 9);
  let cse_122 := cse_13 (ec55528_3449_1_18 i) cse_92 (cse_9 (nat_lit 3) (ec55528_3449_1_18 i) cse_97);
  let cse_123 := cse_38 (ec55528_3449_1_18 i) cse_95 (cse_32 (nat_lit 3) (ec55528_3449_1_18 i) cse_96_1);
  let cse_124 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_181 cse_67 cse_90_1;
  let cse_125 := cse_117 ec55528_3449_1_302 ec55528_3449_1_199 Bool.true Bool.true;
  let cse_126 := cse_81 (ec55528_3449_1_18 i) cse_96 (cse_79 (nat_lit 3) (ec55528_3449_1_18 i) cse_95_1);
  let cse_127 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false cse_1_1).2.1 (cse_73_1.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_220 ec55528_3449_1_687) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1);
  let cse_128 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) ec55528_3449_1_152 cse_21 cse_100;
  let cse_129 := cse_32 (nat_lit 2) cse_21 cse_118;
  let cse_130 := cse_10 (nat_lit 1) cse_21 cse_111;
  let cse_131 := cse_83 (nat_lit 1) cse_23_1 cse_115;
  let cse_132 := cse_37 (nat_lit 1) cse_21 cse_118;
  let cse_133 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_187 cse_53_1 cse_99;
  let cse_134 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_196 cse_75 cse_124;
  let cse_135 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_188 cse_76_1 cse_119;
  let cse_136 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) ec55528_3449_1_182 cse_53_1 cse_128;
  let cse_137 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_206 cse_23_1 cse_134;
  let cse_138 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_195 cse_76_1 cse_133;
  let cse_139 := cse_94 (cse_64_1 cse_123);
  let cse_140 := cse_38 cse_53_1 cse_95 (cse_32 (nat_lit 1) cse_53_1 cse_132);
  let cse_141 := cse_13 cse_53_1 cse_92 (cse_9 (nat_lit 1) cse_53_1 cse_130);
  let cse_142 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) ec55528_3449_1_192 cse_40_1 cse_136;
  let cse_143 := cse_9 (nat_lit 0) cse_76_1 (cse_10 (nat_lit 0) cse_53_1 cse_130);
  let cse_144 := cse_107 ec55528_3449_1_90 cse_76_1 ec55528_3449_1_421 cse_108;
  let cse_145 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_197 cse_85 cse_135;
  let cse_146 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_211 cse_58_1 cse_137;
  let cse_147 := cse_32 (nat_lit 0) cse_76_1 (cse_37 (nat_lit 0) cse_53_1 cse_132);
  let cse_148 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_200 cse_43 cse_138;
  let cse_149 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 126764939130240978693625629900900) ec55528_3449_1_204 cse_142;
  let cse_150 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 126764939130240978693625629900900) ec55528_3449_1_204 cse_142;
  let cse_151 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 126764939130240978693625629900900) ec55528_3449_1_204 cse_142;
  let cse_152 := cse_66_1 (cse_63 (cse_38 cse_21 cse_95 cse_129));
  let cse_153 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 126764939130240978693625629900900) ec55528_3449_1_204 cse_142;
  let cse_154 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 126764939130240978693625629900900) ec55528_3449_1_204 cse_142;
  let cse_155 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_154;
  let cse_156 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_154;
  let cse_157 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_154;
  let cse_158 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_154;
  let cse_159 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_154;
  let cse_160 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_154;
  let cse_161 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_154;
  let cse_162 := cse_156 ec55528_3449_1_63 ec55528_3449_1_210;
  let cse_163 := ec55528_3449_1_87 cse_101 ec55528_3449_1_21 cse_22 cse_87 cse_103;
  let cse_164 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_203 cse_49_1 cse_145;
  let cse_165 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_217 cse_38_1 cse_148;
  let cse_166 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_234 cse_82_1 cse_146;
  let cse_167 := ec55528_3449_1_236 cse_15_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec55528_3449_1_18 i)) cse_44 cse_46 cse_56_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale ec55528_3449_1_220 (nat_lit 4) (ec55528_3449_1_18 i) cse_1_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_1_1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_15_1 (ec55528_3449_1_18 i) Bool.false (nat_lit 4) (nat_lit 0) cse_89_1);
  let cse_168 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_218 cse_43 cse_164;
  let cse_169 := cse_107 ec55528_3449_1_52 ec55528_3449_1_220 ec55528_3449_1_254 cse_144;
  let cse_170 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_227 cse_68_1 cse_165;
  let cse_171 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_244 cse_61_1 cse_166;
  let cse_172 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_224 cse_38_1 cse_168;
  let cse_173 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_242 cse_25 cse_170;
  let cse_174 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_263 cse_72_1 cse_171;
  let cse_175 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_265 ec55528_3449_1_240 cse_173;
  let cse_176 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_247 cse_14_1 cse_172;
  let cse_177 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_271 cse_72 cse_174;
  let cse_178 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_269 C cse_175;
  let cse_179 := cse_107 ec55528_3449_1_3 ec55528_3449_1_107 ec55528_3449_1_169 cse_169;
  let cse_180 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_261 C cse_176;
  let cse_181 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_268 ec55528_3449_1_240 cse_180;
  let cse_182 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_280 cse_44 cse_178;
  let cse_183 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_278 cse_54_1 cse_177;
  let cse_184 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_277 cse_44 cse_181;
  let cse_185 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_282 cse_1_1 cse_182;
  let cse_186 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_291 cse_71_1 cse_183;
  let cse_187 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_288 cse_1_1 cse_184;
  let cse_188 := cse_110 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) cse_179;
  let cse_189 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_298 cse_40_1 cse_185;
  let cse_190 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_306 cse_189;
  let cse_191 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_306 cse_189;
  let cse_192 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_306 cse_189;
  let cse_193 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_306 cse_189;
  let cse_194 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_306 cse_189;
  let cse_195 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_192;
  let cse_196 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_192;
  let cse_197 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_192;
  let cse_198 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_192;
  let cse_199 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_192;
  let cse_200 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_192;
  let cse_201 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_192;
  let cse_202 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_192;
  let cse_203 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_192;
  let cse_204 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_192;
  let cse_205 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_299 cse_41_1 cse_186;
  let cse_206 := cse_197 ec55528_3449_1_63 ec55528_3449_1_316;
  let cse_207 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_296 cse_40_1 cse_187;
  let cse_208 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_309 cse_207;
  let cse_209 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_309 cse_207;
  let cse_210 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_309 cse_207;
  let cse_211 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_309 cse_207;
  let cse_212 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_309 cse_207;
  let cse_213 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_208;
  let cse_214 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_208;
  let cse_215 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_208;
  let cse_216 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_208;
  let cse_217 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_208;
  let cse_218 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_208;
  let cse_219 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_208;
  let cse_220 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_208;
  let cse_221 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_208;
  let cse_222 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_208;
  let cse_223 := cse_218 ec55528_3449_1_63 ec55528_3449_1_314;
  let cse_224 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_304 cse_52 cse_205;
  let cse_225 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 113336867647015345979392) ec55528_3449_1_320 cse_224;
  let cse_226 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 113336867647015345979392) ec55528_3449_1_320 cse_224;
  let cse_227 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113336867647015345979392) ec55528_3449_1_320 cse_224;
  let cse_228 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 113336867647015345979392) ec55528_3449_1_320 cse_224;
  let cse_229 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 113336867647015345979392) ec55528_3449_1_320 cse_224;
  let cse_230 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_227;
  let cse_231 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_227;
  let cse_232 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_227;
  let cse_233 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_227;
  let cse_234 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_227;
  let cse_235 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_227;
  let cse_236 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_227;
  let cse_237 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_227;
  let cse_238 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_227;
  let cse_239 := cse_151 ec55528_3449_1_192 cse_40_1 cse_136 cse_150;
  let cse_240 := cse_235 cse_23_1;
  let cse_241 := ec55528_3449_1_236 cse_2_1 cse_15_1 cse_38_1 cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec55528_3449_1_274 cse_2_1) cse_38_1 cse_51_1 (ec55528_3449_1_239 cse_2_1 ec55528_3449_1_301 cse_47 cse_51_1 ec55528_3449_1_238 cse_16 (ec55528_3449_1_275 cse_47 cse_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left cse_47))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge cse_2_1 ec55528_3449_1_220 cse_47 ec55528_3449_1_301 cse_51_1 cse_16 ec55528_3449_1_238 (ec55528_3449_1_235 cse_47 ec55528_3449_1_63 cse_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right cse_47)))) cse_56_1 cse_3;
  let cse_242 := cse_114 ec55528_3449_1_190 Bool.true (nat_lit 20971071) (cse_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_104) cse_188 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule);
  let cse_243 := cse_112 ec55528_3449_1_106 cse_76_1 ec55528_3449_1_184 ec55528_3449_1_201 (cse_116 ec55528_3449_1_63 ec55528_3449_1_166 (nat_lit 2097152) (cse_109 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) cse_179)) (cse_110 ec55528_3449_1_90 cse_76_1 ec55528_3449_1_421 cse_108);
  let cse_244 := cse_151 ec55528_3449_1_182 cse_53_1 cse_128 cse_239;
  let cse_245 := cse_151 ec55528_3449_1_152 cse_21 cse_100 cse_244;
  let cse_246 := cse_153 ec55528_3449_1_152 cse_21 cse_100 cse_244;
  let cse_247 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec55528_3449_1_126 cse_98 (Nat.add ec55528_3449_1_428 ec55528_3449_1_411) ec55528_3449_1_294 cse_76_1 (Nat.add ec55528_3449_1_189 ec55528_3449_1_205) (ec55528_3449_1_143 ec55528_3449_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_104 ec55528_3449_1_107 ec55528_3449_1_245 ec55528_3449_1_189 ec55528_3449_1_205 (cse_110 ec55528_3449_1_3 ec55528_3449_1_107 ec55528_3449_1_169 cse_169) (cse_113 ec55528_3449_1_220 ec55528_3449_1_194 (nat_lit 64) (cse_110 ec55528_3449_1_52 ec55528_3449_1_220 ec55528_3449_1_254 cse_144))) (cse_109 ec55528_3449_1_90 cse_76_1 ec55528_3449_1_421 cse_108) (nat_lit 9) ((by decide +kernel));
  let cse_248 := cse_191 ec55528_3449_1_298 cse_40_1 cse_185 cse_193;
  let cse_249 := cse_151 ec55528_3449_1_114 cse_15 cse_93_1 cse_245;
  let cse_250 := cse_211 ec55528_3449_1_296 cse_40_1 cse_187 cse_210;
  let cse_251 := cse_229 ec55528_3449_1_304 cse_52 cse_205 cse_225;
  let cse_252 := cse_151 ec55528_3449_1_81 cse_55_1 ec55528_3449_1_487 cse_249;
  let cse_253 := cse_151 ec55528_3449_1_40 ec55528_3449_1_240 ec55528_3449_1_315 cse_252;
  let cse_254 := cse_151 ec55528_3449_1_1 ec55528_3449_1_220 ec55528_3449_1_161 cse_253;
  let cse_255 := cse_117 ec55528_3449_1_428 ec55528_3449_1_411 Bool.true Bool.true (cse_117 ec55528_3449_1_209 ec55528_3449_1_303 Bool.false Bool.true (cse_114 ec55528_3449_1_193 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_104 ec55528_3449_1_107 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_186 (nat_lit 0) (cse_109 ec55528_3449_1_3 ec55528_3449_1_107 ec55528_3449_1_169 cse_169) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_104) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec55528_3449_1_107 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (cse_114 ec55528_3449_1_284 Bool.true (nat_lit 63) (cse_112 ec55528_3449_1_241 ec55528_3449_1_102 ec55528_3449_1_202 ec55528_3449_1_180 (cse_116 ec55528_3449_1_220 ec55528_3449_1_191 (nat_lit 10) (cse_109 ec55528_3449_1_52 ec55528_3449_1_220 ec55528_3449_1_254 cse_144)) (cse_113 ec55528_3449_1_63 ec55528_3449_1_165 (nat_lit 7) cse_188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317 (Nat.add ec55528_3449_1_162 ec55528_3449_1_132) ec55528_3449_1_241 ec55528_3449_1_102 (Nat.mul (nat_lit 10) ec55528_3449_1_139) (Nat.mul (nat_lit 7) ec55528_3449_1_82) (ec55528_3449_1_392 ec55528_3449_1_220 ec55528_3449_1_139 (nat_lit 10) (ec55528_3449_1_367 ec55528_3449_1_25 ec55528_3449_1_220 ec55528_3449_1_159 ec55528_3449_1_376)) (ec55528_3449_1_393 ec55528_3449_1_63 ec55528_3449_1_82 (nat_lit 7) (ec55528_3449_1_369 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec55528_3449_1_589)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec55528_3449_1_378 ec55528_3449_1_251 ec55528_3449_1_97 ec55528_3449_1_162 ec55528_3449_1_132 (ec55528_3449_1_393 ec55528_3449_1_220 ec55528_3449_1_115 (nat_lit 100) (ec55528_3449_1_369 ec55528_3449_1_25 ec55528_3449_1_220 ec55528_3449_1_159 ec55528_3449_1_376)) (ec55528_3449_1_392 ec55528_3449_1_63 ec55528_3449_1_85 (nat_lit 70) (ec55528_3449_1_367 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec55528_3449_1_589)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))));
  let cse_256 := cse_191 ec55528_3449_1_282 cse_1_1 cse_182 cse_248;
  let cse_257 := cse_194 ec55528_3449_1_282 cse_1_1 cse_182 cse_248;
  let cse_258 := cse_153 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 126764939130240978693625629900900)) cse_254;
  let cse_259 := cse_211 ec55528_3449_1_288 cse_1_1 cse_184 cse_250;
  let cse_260 := cse_209 ec55528_3449_1_288 cse_1_1 cse_184 cse_250;
  let cse_261 := cse_229 ec55528_3449_1_299 cse_41_1 cse_186 cse_251;
  let cse_262 := cse_191 ec55528_3449_1_280 cse_44 cse_178 cse_256;
  let cse_263 := cse_211 ec55528_3449_1_277 cse_44 cse_181 cse_259;
  let cse_264 := cse_229 ec55528_3449_1_291 cse_71_1 cse_183 cse_261;
  let cse_265 := cse_191 ec55528_3449_1_269 C cse_175 cse_262;
  let cse_266 := cse_211 ec55528_3449_1_268 ec55528_3449_1_240 cse_180 cse_263;
  let cse_267 := cse_229 ec55528_3449_1_278 cse_54_1 cse_177 cse_264;
  let cse_268 := cse_191 ec55528_3449_1_265 ec55528_3449_1_240 cse_173 cse_265;
  let cse_269 := cse_211 ec55528_3449_1_261 C cse_176 cse_266;
  let cse_270 := cse_229 ec55528_3449_1_271 cse_72 cse_174 cse_267;
  let cse_271 := cse_191 ec55528_3449_1_242 cse_25 cse_170 cse_268;
  let cse_272 := cse_211 ec55528_3449_1_247 cse_14_1 cse_172 cse_269;
  let cse_273 := cse_78_1 (cse_120 (cse_88_1 cse_140) (cse_247 (cse_255 (cse_125 (cse_121 (cse_243 (ec55528_3449_1_116 cse_15 cse_76_1 (ec55528_3449_1_135 cse_35 ec55528_3449_1_435 ec55528_3449_1_106 cse_15 ec55528_3449_1_170 ec55528_3449_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_45 ec55528_3449_1_63 ec55528_3449_1_125 (nat_lit 2097152) (cse_48 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) cse_65)) (cse_41 ec55528_3449_1_50 cse_15 ec55528_3449_1_305 cse_40) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_45 ec55528_3449_1_267 ec55528_3449_1_273 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_45 ec55528_3449_1_250 Bool.false (nat_lit 1048575) (cse_50 ec55528_3449_1_99 ec55528_3449_1_214 ec55528_3449_1_168 ec55528_3449_1_148 (cse_51 ec55528_3449_1_63 ec55528_3449_1_119 (nat_lit 2) (cse_41 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) cse_65)) (cse_48 ec55528_3449_1_26 ec55528_3449_1_214 ec55528_3449_1_154 cse_62) ec55528_3449_1_459)) (cse_50 ec55528_3449_1_221 cse_15 ec55528_3449_1_185 ec55528_3449_1_183 (cse_51 ec55528_3449_1_214 ec55528_3449_1_158 (nat_lit 1048576) (cse_41 ec55528_3449_1_26 ec55528_3449_1_214 ec55528_3449_1_154 cse_62)) (cse_48 ec55528_3449_1_50 cse_15 ec55528_3449_1_305 cse_40) (cse_30 ec55528_3449_1_214 (cse_29 ec55528_3449_1_109 ec55528_3449_1_228 cse_59)).1))) cse_147))) cse_242))));
  let cse_274 := cse_229 ec55528_3449_1_263 cse_72_1 cse_171 cse_270;
  let cse_275 := cse_191 ec55528_3449_1_227 cse_68_1 cse_165 cse_271;
  let cse_276 := cse_211 ec55528_3449_1_224 cse_38_1 cse_168 cse_272;
  let cse_277 := cse_191 ec55528_3449_1_217 cse_38_1 cse_148 cse_275;
  let cse_278 := cse_229 ec55528_3449_1_244 cse_61_1 cse_166 cse_274;
  let cse_279 := cse_211 ec55528_3449_1_218 cse_43 cse_164 cse_276;
  let cse_280 := cse_191 ec55528_3449_1_200 cse_43 cse_138 cse_277;
  let cse_281 := cse_229 ec55528_3449_1_234 cse_82_1 cse_146 cse_278;
  let cse_282 := cse_211 ec55528_3449_1_203 cse_49_1 cse_145 cse_279;
  let cse_283 := cse_191 ec55528_3449_1_195 cse_76_1 cse_133 cse_280;
  let cse_284 := cse_229 ec55528_3449_1_211 cse_58_1 cse_137 cse_281;
  let cse_285 := cse_194 ec55528_3449_1_187 cse_53_1 cse_99 cse_283;
  let cse_286 := cse_191 ec55528_3449_1_187 cse_53_1 cse_99 cse_283;
  let cse_287 := cse_211 ec55528_3449_1_197 cse_85 cse_135 cse_282;
  let cse_288 := cse_226 ec55528_3449_1_206 cse_23_1 cse_134 cse_284;
  let cse_289 := cse_229 ec55528_3449_1_206 cse_23_1 cse_134 cse_284;
  let cse_290 := cse_191 ec55528_3449_1_155 cse_21 cse_62_1 cse_286;
  let cse_291 := cse_211 ec55528_3449_1_188 cse_76_1 cse_119 cse_287;
  let cse_292 := cse_191 ec55528_3449_1_141 (ec55528_3449_1_18 i) cse_31 cse_290;
  let cse_293 := cse_229 ec55528_3449_1_196 cse_75 cse_124 cse_289;
  let cse_294 := cse_226 ec55528_3449_1_196 cse_75 cse_124 cse_289;
  let cse_295 := cse_209 ec55528_3449_1_156 cse_53_1 cse_80 cse_291;
  let cse_296 := cse_211 ec55528_3449_1_156 cse_53_1 cse_80 cse_291;
  let cse_297 := cse_191 ec55528_3449_1_68 cse_4 ec55528_3449_1_422 cse_292;
  let cse_298 := cse_229 ec55528_3449_1_181 cse_67 cse_90_1 cse_293;
  let cse_299 := cse_211 ec55528_3449_1_112 cse_21 cse_49 cse_296;
  let cse_300 := cse_191 ec55528_3449_1_48 ec55528_3449_1_220 ec55528_3449_1_258 cse_297;
  let cse_301 := cse_229 ec55528_3449_1_147 cse_59_1 ec55528_3449_1_534 cse_298;
  let cse_302 := cse_211 ec55528_3449_1_77 cse_15 ec55528_3449_1_423 cse_299;
  let cse_303 := cse_191 ec55528_3449_1_6 ec55528_3449_1_107 ec55528_3449_1_163 cse_300;
  let cse_304 := cse_211 ec55528_3449_1_49 ec55528_3449_1_220 ec55528_3449_1_256 cse_302;
  let cse_305 := cse_229 ec55528_3449_1_131 ec55528_3449_1_232 ec55528_3449_1_462 cse_301;
  let cse_306 := cse_194 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95823514524936271316354006371816959967232000)) cse_303;
  let cse_307 := cse_211 ec55528_3449_1_4 ec55528_3449_1_107 ec55528_3449_1_157 cse_304;
  let cse_308 := cse_229 ec55528_3449_1_67 ec55528_3449_1_214 ec55528_3449_1_289 cse_305;
  let cse_309 := cse_206 (nat_lit 1048576) cse_306;
  let cse_310 := cse_209 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2177807148294006166281820982530020697702400)) cse_307;
  let cse_311 := cse_229 ec55528_3449_1_37 ec55528_3449_1_30 ec55528_3449_1_219 cse_308;
  let cse_312 := cse_223 (nat_lit 1048576) cse_310;
  let cse_313 := cse_229 ec55528_3449_1_5 ec55528_3449_1_29 ec55528_3449_1_167 cse_311;
  let cse_314 := cse_226 ec55528_3449_1_5 ec55528_3449_1_29 ec55528_3449_1_167 cse_311;
  let cse_315 := cse_226 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 113336867647015345979392)) cse_313;
  let cse_316 := cse_230 ec55528_3449_1_63 ec55528_3449_1_334 (nat_lit 1048576) cse_315;
  @And.intro (ec55528_3449_1_13 cse_42 cse_6_1) (And (ec55528_3449_1_24 cse_26 cse_9_1) (ec55528_3449_1_22 cse_6_1 cse_69_1)) (@Classical.byContradiction (ec55528_3449_1_13 cse_42 cse_6_1) fun (h : Not (ec55528_3449_1_13 cse_42 cse_6_1)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_306 cse_189 (Nat.add ec55528_3449_1_685 ec55528_3449_1_689) (cse_202 ec55528_3449_1_685 ec55528_3449_1_689 Bool.true Bool.true (cse_202 ec55528_3449_1_660 ec55528_3449_1_680 Bool.true Bool.true (cse_202 ec55528_3449_1_619 ec55528_3449_1_594 Bool.true Bool.true (cse_202 ec55528_3449_1_571 ec55528_3449_1_352 Bool.false Bool.true (cse_196 ec55528_3449_1_564 Bool.false (nat_lit 118541097369599) (cse_199 cse_43 cse_68_1 ec55528_3449_1_431 ec55528_3449_1_449 (cse_190 ec55528_3449_1_200 cse_43 cse_138 cse_277) (cse_194 ec55528_3449_1_227 cse_68_1 cse_165 cse_271) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false cse_6_1 cse_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt cse_42 cse_6_1 h) (cse_48_1.1 (ec55528_3449_1_91 ec55528_3449_1_307 (Nat.add ec55528_3449_1_175 ec55528_3449_1_212) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_214 (nat_lit 0) ec55528_3449_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec55528_3449_1_355) (ec55528_3449_1_353 ec55528_3449_1_21 ec55528_3449_1_214 ec55528_3449_1_150 ec55528_3449_1_354) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec55528_3449_1_355 ec55528_3449_1_175 ec55528_3449_1_212 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec55528_3449_1_355 ec55528_3449_1_127 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec55528_3449_1_355 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec55528_3449_1_355) (ec55528_3449_1_351 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec55528_3449_1_576) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec55528_3449_1_355 ec55528_3449_1_99 ec55528_3449_1_214 ec55528_3449_1_110 ec55528_3449_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec55528_3449_1_355 ec55528_3449_1_63 ec55528_3449_1_75 (nat_lit 2) (ec55528_3449_1_353 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec55528_3449_1_576)) (ec55528_3449_1_351 ec55528_3449_1_21 ec55528_3449_1_214 ec55528_3449_1_150 ec55528_3449_1_354) ec55528_3449_1_292))))))) (cse_196 ec55528_3449_1_332 Bool.true (nat_lit 23955878631234067807011008280542273176862719) (cse_204 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_316 cse_200 cse_306 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_202 ec55528_3449_1_368 ec55528_3449_1_516 Bool.false Bool.true (cse_196 ec55528_3449_1_340 Bool.false (nat_lit 19815838360430182399) (cse_203 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_107 (nat_lit 0) ec55528_3449_1_338 cse_200 (cse_194 ec55528_3449_1_6 ec55528_3449_1_107 ec55528_3449_1_163 cse_300) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (cse_196 ec55528_3449_1_509 Bool.true (nat_lit 198158383604301823) (cse_204 ec55528_3449_1_251 ec55528_3449_1_97 ec55528_3449_1_365 ec55528_3449_1_335 (cse_198 ec55528_3449_1_220 ec55528_3449_1_339 (nat_lit 100) (cse_190 ec55528_3449_1_48 ec55528_3449_1_220 ec55528_3449_1_258 cse_297)) (cse_206 (nat_lit 70) cse_306) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))) (cse_202 ec55528_3449_1_648 ec55528_3449_1_672 Bool.true Bool.false (cse_202 ec55528_3449_1_541 ec55528_3449_1_566 Bool.true Bool.false (cse_196 ec55528_3449_1_538 Bool.true (nat_lit 113049599) (cse_204 cse_4 cse_76_1 ec55528_3449_1_360 ec55528_3449_1_414 (cse_190 ec55528_3449_1_68 cse_4 ec55528_3449_1_422 cse_292) (cse_194 ec55528_3449_1_195 cse_76_1 cse_133 cse_280) cse_143)) (cse_196 ec55528_3449_1_558 Bool.false (nat_lit 118541097369599) (cse_203 cse_38_1 cse_43 ec55528_3449_1_441 ec55528_3449_1_425 (cse_190 ec55528_3449_1_217 cse_38_1 cse_148 cse_275) (cse_194 ec55528_3449_1_200 cse_43 cse_138 cse_277) cse_65_1))) (cse_202 ec55528_3449_1_582 ec55528_3449_1_663 Bool.false Bool.false (cse_196 ec55528_3449_1_578 Bool.false (nat_lit 118541097369599) (cse_201 cse_68_1 cse_25 ec55528_3449_1_451 ec55528_3449_1_457 (cse_190 ec55528_3449_1_227 cse_68_1 cse_165 cse_271) (cse_194 ec55528_3449_1_242 cse_25 cse_170 cse_268) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false cse_25).2)) (cse_202 ec55528_3449_1_626 ec55528_3449_1_591 Bool.false Bool.false (cse_196 ec55528_3449_1_625 Bool.false (nat_lit 118541097369599) (cse_201 cse_25 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec55528_3449_1_18 i) C) ec55528_3449_1_456 ec55528_3449_1_559 (cse_190 ec55528_3449_1_242 cse_25 cse_170 cse_268) (cse_195 (ec55528_3449_1_18 i) C ec55528_3449_1_386 ec55528_3449_1_477 (cse_194 ec55528_3449_1_141 (ec55528_3449_1_18 i) cse_31 cse_290) (cse_194 ec55528_3449_1_269 C cse_175 cse_262)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec55528_3449_1_18 i) C))) (cse_196 ec55528_3449_1_585 Bool.false (nat_lit 118541097369599) (cse_203 cse_44 cse_38_1 ec55528_3449_1_484 ec55528_3449_1_437 (cse_190 ec55528_3449_1_280 cse_44 cse_178 cse_256) (cse_194 ec55528_3449_1_217 cse_38_1 cse_148 cse_275) cse_241)))))) (cse_202 ec55528_3449_1_677 ec55528_3449_1_681 Bool.true Bool.true (cse_202 ec55528_3449_1_654 ec55528_3449_1_659 Bool.false Bool.true (cse_202 ec55528_3449_1_600 ec55528_3449_1_567 Bool.false Bool.false (cse_196 ec55528_3449_1_598 Bool.false (nat_lit 118541097369599) (cse_203 cse_46 cse_44 ec55528_3449_1_496 ec55528_3449_1_483 (cse_198 cse_1_1 ec55528_3449_1_491 (nat_lit 4) (cse_190 ec55528_3449_1_282 cse_1_1 cse_182 cse_248)) (cse_194 ec55528_3449_1_280 cse_44 cse_178 cse_256) cse_167)) (cse_196 ec55528_3449_1_560 Bool.false (nat_lit 113049599) (cse_199 cse_2 cse_4 ec55528_3449_1_481 ec55528_3449_1_358 (cse_198 C ec55528_3449_1_474 (nat_lit 1048576) (cse_190 ec55528_3449_1_269 C cse_175 cse_262)) (cse_194 ec55528_3449_1_68 cse_4 ec55528_3449_1_422 cse_292) (cse_14 C (cse_7 ec55528_3449_1_228 cse_1 cse_57)).1))) (cse_202 ec55528_3449_1_606 ec55528_3449_1_613 Bool.true Bool.true (cse_196 ec55528_3449_1_604 Bool.true (nat_lit 19815838360430182399) (cse_204 cse_81_1 cse_60 ec55528_3449_1_419 ec55528_3449_1_518 (cse_198 cse_53_1 ec55528_3449_1_405 (nat_lit 65536) (cse_190 ec55528_3449_1_187 cse_53_1 cse_99 cse_283)) (cse_195 cse_21 ec55528_3449_1_100 ec55528_3449_1_399 ec55528_3449_1_327 (cse_194 ec55528_3449_1_155 cse_21 cse_62_1 cse_286) cse_309) (cse_66_1 (cse_63 (cse_13 cse_21 cse_92 (cse_9 (nat_lit 2) cse_21 cse_111)))))) (cse_196 ec55528_3449_1_608 Bool.true (nat_lit 1724) (cse_204 cse_92_1 cse_77 ec55528_3449_1_426 ec55528_3449_1_527 (cse_198 cse_76_1 ec55528_3449_1_415 (nat_lit 65536) (cse_190 ec55528_3449_1_195 cse_76_1 cse_133 cse_280)) (cse_195 cse_53_1 ec55528_3449_1_100 ec55528_3449_1_410 ec55528_3449_1_327 cse_285 cse_309) (cse_86 (cse_79_1 cse_141)))))) (cse_202 ec55528_3449_1_668 ec55528_3449_1_666 Bool.true Bool.true (cse_202 ec55528_3449_1_639 ec55528_3449_1_636 Bool.false Bool.true (cse_196 ec55528_3449_1_635 Bool.false (nat_lit 19815838360430182399) (cse_203 cse_33_1 cse_40_1 ec55528_3449_1_557 ec55528_3449_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_192 ec55528_3449_1_240 cse_21 ec55528_3449_1_470 ec55528_3449_1_394 (cse_190 ec55528_3449_1_265 ec55528_3449_1_240 cse_173 cse_265) (cse_190 ec55528_3449_1_155 cse_21 cse_62_1 cse_286)) (cse_194 ec55528_3449_1_298 cse_40_1 cse_185 cse_193) (cse_94 (cse_64_1 cse_122)))) (cse_196 ec55528_3449_1_632 Bool.true (nat_lit 302365697638399) (cse_204 cse_75_1 cse_37_1 ec55528_3449_1_506 ec55528_3449_1_551 (cse_198 cse_40_1 ec55528_3449_1_494 (nat_lit 65536) (cse_190 ec55528_3449_1_298 cse_40_1 cse_185 cse_193)) (cse_195 cse_1_1 ec55528_3449_1_100 ec55528_3449_1_488 ec55528_3449_1_327 cse_257 cse_309) cse_127))) (cse_202 ec55528_3449_1_615 ec55528_3449_1_649 Bool.true Bool.true (cse_196 ec55528_3449_1_610 Bool.true (nat_lit 19815838360430182399) (cse_204 ec55528_3449_1_107 ec55528_3449_1_401 ec55528_3449_1_333 ec55528_3449_1_548 (cse_190 ec55528_3449_1_6 ec55528_3449_1_107 ec55528_3449_1_163 cse_300) (cse_195 ec55528_3449_1_240 ec55528_3449_1_249 ec55528_3449_1_465 ec55528_3449_1_362 (cse_194 ec55528_3449_1_265 ec55528_3449_1_240 cse_173 cse_265) (cse_197 ec55528_3449_1_220 ec55528_3449_1_349 (nat_lit 1) (cse_194 ec55528_3449_1_48 ec55528_3449_1_220 ec55528_3449_1_258 cse_297))) ec55528_3449_1_691)) (cse_202 ec55528_3449_1_536 ec55528_3449_1_581 Bool.true Bool.true (cse_196 ec55528_3449_1_526 Bool.true (nat_lit 1298650782789152433764674) (cse_204 ec55528_3449_1_103 cse_53_1 ec55528_3449_1_329 ec55528_3449_1_410 (cse_198 ec55528_3449_1_63 ec55528_3449_1_322 (nat_lit 18446744073709551616) (cse_190 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95823514524936271316354006371816959967232000)) cse_303)) cse_285 (cse_78_1 (cse_120 (cse_88_1 cse_141) (cse_247 (cse_255 (cse_125 (cse_121 (cse_243 (ec55528_3449_1_116 cse_4 cse_76_1 (ec55528_3449_1_135 cse_12 ec55528_3449_1_435 ec55528_3449_1_106 cse_4 ec55528_3449_1_170 ec55528_3449_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_19 ec55528_3449_1_63 ec55528_3449_1_125 (nat_lit 2097152) (cse_24 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) cse_64)) (cse_23 ec55528_3449_1_50 cse_4 ec55528_3449_1_305 cse_20) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_19 ec55528_3449_1_267 ec55528_3449_1_273 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_19 ec55528_3449_1_250 Bool.false (nat_lit 1048575) (cse_36 ec55528_3449_1_99 ec55528_3449_1_214 ec55528_3449_1_168 ec55528_3449_1_148 (cse_33 ec55528_3449_1_63 ec55528_3449_1_119 (nat_lit 2) (cse_23 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) cse_64)) (cse_24 ec55528_3449_1_26 ec55528_3449_1_214 ec55528_3449_1_154 cse_61) ec55528_3449_1_459)) (cse_36 ec55528_3449_1_221 cse_4 ec55528_3449_1_185 ec55528_3449_1_183 (cse_33 ec55528_3449_1_214 ec55528_3449_1_158 (nat_lit 1048576) (cse_23 ec55528_3449_1_26 ec55528_3449_1_214 ec55528_3449_1_154 cse_61)) (cse_24 ec55528_3449_1_50 cse_4 ec55528_3449_1_305 cse_20) (cse_14 ec55528_3449_1_214 (cse_6 ec55528_3449_1_228 cse_1 cse_57)).1))) cse_143))) cse_242))))))) (cse_196 ec55528_3449_1_577 Bool.true (nat_lit 1717986918399) (cse_204 cse_24_1 cse_30_1 ec55528_3449_1_397 ec55528_3449_1_501 (cse_198 (ec55528_3449_1_18 i) ec55528_3449_1_387 (nat_lit 69) (cse_190 ec55528_3449_1_141 (ec55528_3449_1_18 i) cse_31 cse_290)) (cse_197 cse_1_1 ec55528_3449_1_488 (nat_lit 100) cse_257) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec55528_3449_1_18 i) ec55528_3449_1_101 ec55528_3449_1_251 cse_24_1 cse_30_1 (cse_7_1 (nat_lit 69) ec55528_3449_1_63 (ec55528_3449_1_18 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join cse_27_1 (ec55528_3449_1_18 i) cse_27_1 (cse_8 ec55528_3449_1_63 cse_27_1 ec55528_3449_1_63 cse_27_1 cse_4_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec55528_3449_1_63) cse_36_1) cse_4_1)) (cse_7_1 (nat_lit 100) ec55528_3449_1_220 cse_1_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (cse_5 ec55528_3449_1_220) cse_1_1 cse_39_1 (cse_8 ec55528_3449_1_220 cse_27_1 ec55528_3449_1_301 cse_39_1 cse_4_1 ec55528_3449_1_238 (ec55528_3449_1_235 cse_27_1 ec55528_3449_1_63 cse_27_1 cse_36_1)) (ec55528_3449_1_239 (ec55528_3449_1_18 i) ec55528_3449_1_301 cse_27_1 cse_39_1 ec55528_3449_1_238 cse_4_1 (ec55528_3449_1_275 cse_27_1 cse_27_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left cse_27_1))))) cse_122 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))))))) ((by decide +kernel)))
    (@And.intro (ec55528_3449_1_24 cse_26 cse_9_1) (ec55528_3449_1_22 cse_6_1 cse_69_1)
      (@Classical.byContradiction (ec55528_3449_1_24 cse_26 cse_9_1) fun (h : Not (ec55528_3449_1_24 cse_26 cse_9_1)) ↦
        let cse_0_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe cse_26 cse_9_1 h).1;
        let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_35_1 cse_34 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_19_1 cse_35_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_9_1).1 cse_0_1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe cse_35_1 cse_34 cse_32_1);
        OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 113336867647015345979392) ec55528_3449_1_320 cse_224 (Nat.add ec55528_3449_1_686 ec55528_3449_1_690) (cse_232 ec55528_3449_1_686 ec55528_3449_1_690 Bool.true Bool.true (cse_232 ec55528_3449_1_669 ec55528_3449_1_678 Bool.true Bool.false (cse_232 ec55528_3449_1_624 ec55528_3449_1_647 Bool.true Bool.true (cse_232 ec55528_3449_1_583 ec55528_3449_1_371 Bool.false Bool.true (cse_231 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) cse_72) cse_75 ec55528_3449_1_492 ec55528_3449_1_427 (cse_236 cse_72 ec55528_3449_1_480 (nat_lit 1048576) (cse_228 ec55528_3449_1_271 cse_72 cse_174 cse_267)) cse_294 (cse_82 cse_72 (cse_78 ec55528_3449_1_228 cse_73 cse_93)).1) (cse_233 ec55528_3449_1_346 Bool.true (nat_lit 18889321814091476500479) (cse_237 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_227) cse_315 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_232 ec55528_3449_1_575 ec55528_3449_1_533 Bool.true Bool.false (cse_233 ec55528_3449_1_570 Bool.true (nat_lit 9007199254740991) (cse_237 cse_75 cse_82_1 ec55528_3449_1_430 ec55528_3449_1_461 (cse_228 ec55528_3449_1_196 cse_75 cse_124 cse_289) (cse_226 ec55528_3449_1_234 cse_82_1 cse_146 cse_278) (cse_79 (nat_lit 0) cse_82_1 (cse_83 (nat_lit 0) cse_58_1 cse_131)))) (cse_233 ec55528_3449_1_520 Bool.false (nat_lit 9444732965739289378815) (cse_234 ec55528_3449_1_99 ec55528_3449_1_214 ec55528_3449_1_341 ec55528_3449_1_391 (cse_236 ec55528_3449_1_63 ec55528_3449_1_325 (nat_lit 2) (cse_228 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 113336867647015345979392)) cse_313)) (cse_226 ec55528_3449_1_67 ec55528_3449_1_214 ec55528_3449_1_289 cse_305) ec55528_3449_1_292)))) (cse_232 ec55528_3449_1_645 ec55528_3449_1_671 Bool.false Bool.false (cse_232 ec55528_3449_1_532 ec55528_3449_1_572 Bool.false Bool.false (cse_233 ec55528_3449_1_522 Bool.false (nat_lit 3145727) (cse_238 ec55528_3449_1_232 ec55528_3449_1_63 ec55528_3449_1_402 ec55528_3449_1_334 (cse_228 ec55528_3449_1_131 ec55528_3449_1_232 ec55528_3449_1_462 cse_301) cse_315 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec55528_3449_1_232 ec55528_3449_1_63 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_233 ec55528_3449_1_565 Bool.false (nat_lit 1048575) (cse_234 cse_61_1 cse_59_1 ec55528_3449_1_466 ec55528_3449_1_406 (cse_228 ec55528_3449_1_244 cse_61_1 cse_166 cse_274) (cse_226 ec55528_3449_1_147 cse_59_1 ec55528_3449_1_534 cse_298) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_19_1 cse_18 cse_0)))) (cse_232 ec55528_3449_1_579 ec55528_3449_1_655 Bool.false Bool.false (cse_233 ec55528_3449_1_573 Bool.false (nat_lit 1048575) (cse_238 cse_67 cse_72_1 ec55528_3449_1_412 ec55528_3449_1_472 (cse_228 ec55528_3449_1_181 cse_67 cse_90_1 cse_293) (cse_226 ec55528_3449_1_263 cse_72_1 cse_171 cse_270) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_35_1 cse_34 cse_32_1))) (cse_232 ec55528_3449_1_586 ec55528_3449_1_605 Bool.false Bool.false (cse_233 ec55528_3449_1_580 Bool.false (nat_lit 1048575) (cse_234 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) cse_23_1) cse_61_1 ec55528_3449_1_446 ec55528_3449_1_467 (cse_236 cse_23_1 ec55528_3449_1_440 (nat_lit 3) (cse_228 ec55528_3449_1_206 cse_23_1 cse_134 cse_284)) (cse_226 ec55528_3449_1_244 cse_61_1 cse_166 cse_274) cse_84.2.1)) (cse_233 ec55528_3449_1_599 Bool.false (nat_lit 1048575) (cse_238 cse_54_1 cse_71_1 ec55528_3449_1_493 ec55528_3449_1_499 (cse_228 ec55528_3449_1_278 cse_54_1 cse_177 cse_264) (cse_226 ec55528_3449_1_291 cse_71_1 cse_183 cse_261) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_17 cse_29_1 cse_20_1))))))) (cse_232 ec55528_3449_1_679 ec55528_3449_1_684 Bool.true Bool.true (cse_232 ec55528_3449_1_651 ec55528_3449_1_665 Bool.false Bool.true (cse_232 ec55528_3449_1_616 ec55528_3449_1_535 Bool.false Bool.false (cse_233 ec55528_3449_1_612 Bool.false (nat_lit 1048575) (cse_238 cse_41_1 cse_52 ec55528_3449_1_503 ec55528_3449_1_507 (cse_228 ec55528_3449_1_299 cse_41_1 cse_186 cse_251) (cse_226 ec55528_3449_1_304 cse_52 cse_205 cse_225) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_2_1 cse_15_1 cse_3))) (cse_233 ec55528_3449_1_528 Bool.false (nat_lit 3145727) (cse_238 ec55528_3449_1_29 ec55528_3449_1_232 ec55528_3449_1_344 ec55528_3449_1_400 (cse_228 ec55528_3449_1_5 ec55528_3449_1_29 ec55528_3449_1_167 cse_311) (cse_226 ec55528_3449_1_131 ec55528_3449_1_232 ec55528_3449_1_462 cse_301) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (cse_232 ec55528_3449_1_529 ec55528_3449_1_657 Bool.false Bool.true (cse_233 ec55528_3449_1_519 Bool.false (nat_lit 1048575) (cse_238 ec55528_3449_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec55528_3449_1_29) ec55528_3449_1_359 ec55528_3449_1_363 (cse_228 ec55528_3449_1_37 ec55528_3449_1_30 ec55528_3449_1_219 cse_308) (cse_230 ec55528_3449_1_29 ec55528_3449_1_345 (nat_lit 2) cse_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))))) (cse_232 ec55528_3449_1_547 ec55528_3449_1_621 Bool.false Bool.true (cse_233 ec55528_3449_1_544 Bool.false (nat_lit 9007199254740990) (cse_231 ec55528_3449_1_221 cse_75 ec55528_3449_1_395 ec55528_3449_1_427 (cse_236 ec55528_3449_1_214 ec55528_3449_1_385 (nat_lit 1048576) (cse_228 ec55528_3449_1_67 ec55528_3449_1_214 ec55528_3449_1_289 cse_305)) cse_294 (cse_82 ec55528_3449_1_214 (cse_76 ec55528_3449_1_228 cse_73 cse_93)).1)) (cse_233 ec55528_3449_1_620 Bool.true (nat_lit 2097151) (cse_237 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_58_1) (cse_45_1 ec55528_3449_1_100) ec55528_3449_1_455 ec55528_3449_1_540 (cse_236 cse_58_1 ec55528_3449_1_453 (nat_lit 65536) (cse_228 ec55528_3449_1_211 cse_58_1 cse_137 cse_281)) (cse_240 ec55528_3449_1_100 ec55528_3449_1_438 ec55528_3449_1_348 cse_288 cse_316) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true cse_23_1).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_23_1 (cse_81 cse_23_1 cse_96 (cse_79 (nat_lit 2) cse_23_1 cse_115))))))))) (cse_232 ec55528_3449_1_667 ec55528_3449_1_674 Bool.true Bool.true (cse_232 ec55528_3449_1_623 ec55528_3449_1_644 Bool.true Bool.false (cse_233 ec55528_3449_1_622 Bool.true (nat_lit 137438953471) (cse_237 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_82_1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_58_1 ec55528_3449_1_100) ec55528_3449_1_469 ec55528_3449_1_543 (cse_236 cse_82_1 ec55528_3449_1_460 (nat_lit 65536) (cse_228 ec55528_3449_1_234 cse_82_1 cse_146 cse_278)) (cse_235 cse_58_1 ec55528_3449_1_100 ec55528_3449_1_452 ec55528_3449_1_348 (cse_226 ec55528_3449_1_211 cse_58_1 cse_137 cse_281) cse_316) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true cse_58_1).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_58_1 (cse_81 cse_58_1 cse_96 (cse_79 (nat_lit 1) cse_58_1 cse_131)))))) (cse_233 ec55528_3449_1_643 Bool.false (nat_lit 1048575) (cse_238 cse_72_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_72 cse_54_1) ec55528_3449_1_476 ec55528_3449_1_595 (cse_228 ec55528_3449_1_263 cse_72_1 cse_171 cse_270) (cse_235 cse_72 cse_54_1 ec55528_3449_1_482 ec55528_3449_1_489 (cse_226 ec55528_3449_1_271 cse_72 cse_174 cse_267) (cse_226 ec55528_3449_1_278 cse_54_1 cse_177 cse_264)) ((cse_71 cse_17).2.2.2.2.2.2.2.2.2.2.1 cse_1)))) (cse_232 ec55528_3449_1_630 ec55528_3449_1_661 Bool.false Bool.true (cse_233 ec55528_3449_1_627 Bool.false (nat_lit 1048575) (cse_238 cse_52 (cse_45_1 ec55528_3449_1_30) ec55528_3449_1_508 ec55528_3449_1_542 (cse_228 ec55528_3449_1_304 cse_52 cse_205 cse_225) (cse_240 ec55528_3449_1_30 ec55528_3449_1_438 ec55528_3449_1_361 cse_288 (cse_226 ec55528_3449_1_37 ec55528_3449_1_30 ec55528_3449_1_219 cse_308)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true cse_15_1 (ec55528_3449_1_18 i) Bool.false (nat_lit 4) (nat_lit 1) cse_89_1 ((by decide +kernel))).1 cse_126))) (cse_232 ec55528_3449_1_641 ec55528_3449_1_546 Bool.false Bool.true (cse_233 ec55528_3449_1_640 Bool.false (nat_lit 1048575) (cse_238 cse_71_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_41_1 ec55528_3449_1_29) ec55528_3449_1_500 ec55528_3449_1_569 (cse_228 ec55528_3449_1_291 cse_71_1 cse_183 cse_261) (cse_235 cse_41_1 ec55528_3449_1_29 ec55528_3449_1_505 ec55528_3449_1_345 (cse_226 ec55528_3449_1_299 cse_41_1 cse_186 cse_251) cse_314) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true cse_29_1 cse_2_1 Bool.false (nat_lit 2) (nat_lit 1) cse_91 ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_2_1 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_2_1 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_22 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((cse_71 cse_2_1).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_66).1) (ec55528_3449_1_91 cse_101 (Nat.add ec55528_3449_1_127 ec55528_3449_1_215) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_22 (nat_lit 0) ec55528_3449_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_106) (cse_102 ec55528_3449_1_21 cse_22 cse_87 cse_103) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_106 ec55528_3449_1_127 ec55528_3449_1_215 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_50_1 (nat_lit 0) ec55528_3449_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_106) (cse_105 (nat_lit 1) cse_50_1 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_163) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_34 cse_50_1 cse_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe cse_34 cse_50_1 (cse_69 cse_17 cse_29_1 cse_34 cse_50_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_34) cse_74 cse_20_1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_106 cse_50_1 cse_57_1 ec55528_3449_1_75 ec55528_3449_1_146 (cse_102 (nat_lit 1) cse_50_1 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_163) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_106 cse_22 ec55528_3449_1_124 (nat_lit 2) (cse_105 ec55528_3449_1_21 cse_22 cse_87 cse_103)) (cse_69 cse_29_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_2_1) cse_50_1 cse_57_1 cse_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale cse_68 (nat_lit 2) cse_2_1 cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_29_1 cse_2_1 Bool.false (nat_lit 2) (nat_lit 0) cse_91)))))))))) (cse_233 ec55528_3449_1_545 Bool.true (nat_lit 1048575) (cse_237 cse_59_1 cse_67 ec55528_3449_1_404 ec55528_3449_1_418 (cse_228 ec55528_3449_1_147 cse_59_1 ec55528_3449_1_534 cse_298) (cse_226 ec55528_3449_1_181 cse_67 cse_90_1 cse_293) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_19_1 cse_35_1 cse_0_1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_18 cse_19_1 (cse_84.1 cse_126) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_19_1 cse_18 cse_0)))))))))) ((by decide +kernel)))
      (@Classical.byContradiction (ec55528_3449_1_22 cse_6_1 cse_69_1) fun (h : Not (ec55528_3449_1_22 cse_6_1 cse_69_1)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 126764939130240978693625629900900) ec55528_3449_1_204 cse_142 (Nat.add ec55528_3449_1_642 ec55528_3449_1_670) (cse_159 ec55528_3449_1_642 ec55528_3449_1_670 Bool.true Bool.true (cse_159 ec55528_3449_1_514 ec55528_3449_1_556 Bool.true Bool.true (cse_159 ec55528_3449_1_463 ec55528_3449_1_255 Bool.true Bool.true (cse_161 ec55528_3449_1_450 Bool.true (nat_lit 24) (cse_157 cse_15 cse_21 ec55528_3449_1_270 ec55528_3449_1_279 (cse_149 ec55528_3449_1_114 cse_15 cse_93_1 cse_245) cse_246 cse_129)) (cse_161 ec55528_3449_1_225 Bool.true (nat_lit 31691234782560244644200392949759) (cse_157 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_154) cse_258 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_159 ec55528_3449_1_403 ec55528_3449_1_464 Bool.true Bool.false (cse_161 ec55528_3449_1_384 Bool.true (nat_lit 786431) (cse_157 ec55528_3449_1_251 ec55528_3449_1_97 ec55528_3449_1_246 ec55528_3449_1_226 (cse_160 ec55528_3449_1_220 ec55528_3449_1_222 (nat_lit 100) (cse_149 ec55528_3449_1_1 ec55528_3449_1_220 ec55528_3449_1_161 cse_253)) (cse_162 (nat_lit 70) cse_258) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (cse_161 ec55528_3449_1_448 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_154 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_21) cse_55_1 ec55528_3449_1_286 ec55528_3449_1_260 (cse_160 cse_21 ec55528_3449_1_276 (nat_lit 2) (cse_149 ec55528_3449_1_152 cse_21 cse_100 cse_244)) (cse_153 ec55528_3449_1_81 cse_55_1 ec55528_3449_1_487 cse_249) cse_83_1.2.1)))) (cse_159 ec55528_3449_1_611 ec55528_3449_1_650 Bool.true Bool.true (cse_159 ec55528_3449_1_444 ec55528_3449_1_525 Bool.false Bool.true (cse_161 ec55528_3449_1_432 Bool.false (nat_lit 24) (cse_158 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec55528_3449_1_240) cse_15 ec55528_3449_1_262 ec55528_3449_1_272 (cse_160 ec55528_3449_1_240 ec55528_3449_1_253 (nat_lit 1048576) (cse_149 ec55528_3449_1_40 ec55528_3449_1_240 ec55528_3449_1_315 cse_252)) (cse_153 ec55528_3449_1_114 cse_15 cse_93_1 cse_245) (cse_30 ec55528_3449_1_240 (cse_29 cse_1 ec55528_3449_1_266 cse_58)).1)) (cse_161 ec55528_3449_1_513 Bool.true (nat_lit 26214374) (cse_157 cse_81_1 cse_60 ec55528_3449_1_297 ec55528_3449_1_413 (cse_160 cse_53_1 ec55528_3449_1_287 (nat_lit 65536) (cse_149 ec55528_3449_1_182 cse_53_1 cse_128 cse_239)) (cse_155 cse_21 ec55528_3449_1_100 ec55528_3449_1_279 ec55528_3449_1_229 cse_246 (cse_162 (nat_lit 1048576) cse_258)) cse_152))) (cse_159 ec55528_3449_1_530 ec55528_3449_1_609 Bool.false Bool.true (cse_161 ec55528_3449_1_521 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_154 cse_40_1 cse_33_1 ec55528_3449_1_300 ec55528_3449_1_424 (cse_149 ec55528_3449_1_192 cse_40_1 cse_136 cse_150) (cse_155 ec55528_3449_1_240 cse_21 ec55528_3449_1_243 ec55528_3449_1_279 (cse_153 ec55528_3449_1_40 ec55528_3449_1_240 ec55528_3449_1_315 cse_252) cse_246) cse_139)) (cse_159 ec55528_3449_1_442 ec55528_3449_1_517 Bool.true Bool.false (cse_161 ec55528_3449_1_429 Bool.true (nat_lit 1717985279999) (cse_157 ec55528_3449_1_103 cse_53_1 ec55528_3449_1_230 ec55528_3449_1_283 (cse_160 ec55528_3449_1_63 ec55528_3449_1_216 (nat_lit 18446744073709551616) (cse_149 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 126764939130240978693625629900900)) cse_254)) (cse_153 ec55528_3449_1_182 cse_53_1 cse_128 cse_239) cse_273)) (cse_161 ec55528_3449_1_511 Bool.false (nat_lit 26214399) (cse_158 cse_55_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_40_1 ec55528_3449_1_252) ec55528_3449_1_264 ec55528_3449_1_454 (cse_149 ec55528_3449_1_81 cse_55_1 ec55528_3449_1_487 cse_249) (cse_155 cse_40_1 ec55528_3449_1_252 ec55528_3449_1_295 ec55528_3449_1_248 (cse_153 ec55528_3449_1_192 cse_40_1 cse_136 cse_150) (cse_156 ec55528_3449_1_220 ec55528_3449_1_231 (nat_lit 3) (cse_153 ec55528_3449_1_1 ec55528_3449_1_220 ec55528_3449_1_161 cse_253))) (ec55528_3449_1_35 (nat_lit 3) cse_14_1 cse_1_1 (cse_83_1.1 cse_123) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_309 cse_207 (Nat.add ec55528_3449_1_683 ec55528_3449_1_688) cse_14_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) cse_1_1) (ec55528_3449_1_310 ec55528_3449_1_247) (Nat.mul (nat_lit 8) ec55528_3449_1_490) (cse_209 ec55528_3449_1_247 cse_14_1 cse_172 cse_269) (cse_221 cse_1_1 ec55528_3449_1_490 (nat_lit 8) (cse_212 ec55528_3449_1_288 cse_1_1 cse_184 cse_250)) (nat_lit 1717986918399) ((by decide +kernel)) Bool.true (cse_213 ec55528_3449_1_683 ec55528_3449_1_688 Bool.true Bool.true (cse_213 ec55528_3449_1_658 ec55528_3449_1_675 Bool.true Bool.true (cse_213 ec55528_3449_1_618 ec55528_3449_1_593 Bool.true Bool.true (cse_213 ec55528_3449_1_563 ec55528_3449_1_350 Bool.true Bool.true (cse_215 ec55528_3449_1_553 Bool.true (nat_lit 1717986918399) (cse_217 cse_85 cse_43 ec55528_3449_1_416 ec55528_3449_1_436 (cse_212 ec55528_3449_1_197 cse_85 cse_135 cse_282) (cse_209 ec55528_3449_1_218 cse_43 cse_164 cse_276) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false cse_69_1 cse_6_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_6_1 cse_69_1 h) cse_70.1))) (cse_215 ec55528_3449_1_337 Bool.true (nat_lit 544451787073501541068694033990644143226879) (cse_217 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_63 (nat_lit 0) ec55528_3449_1_314 cse_216 cse_310 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_213 ec55528_3449_1_379 ec55528_3449_1_515 Bool.false Bool.true (cse_215 ec55528_3449_1_347 Bool.false (nat_lit 450359962737049599) (cse_220 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec55528_3449_1_107 (nat_lit 0) ec55528_3449_1_326 cse_216 (cse_209 ec55528_3449_1_4 ec55528_3449_1_107 ec55528_3449_1_157 cse_304) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (cse_215 ec55528_3449_1_510 Bool.true (nat_lit 4503599627370495) (cse_217 ec55528_3449_1_251 ec55528_3449_1_97 ec55528_3449_1_366 ec55528_3449_1_336 (cse_221 ec55528_3449_1_220 ec55528_3449_1_343 (nat_lit 100) (cse_212 ec55528_3449_1_49 ec55528_3449_1_220 ec55528_3449_1_256 cse_302)) (cse_223 (nat_lit 70) cse_310) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))) (cse_213 ec55528_3449_1_646 ec55528_3449_1_662 Bool.true Bool.false (cse_213 ec55528_3449_1_539 ec55528_3449_1_555 Bool.true Bool.false (cse_215 ec55528_3449_1_537 Bool.true (nat_lit 1638399) (cse_217 cse_15 cse_76_1 ec55528_3449_1_364 ec55528_3449_1_409 (cse_212 ec55528_3449_1_77 cse_15 ec55528_3449_1_423 cse_299) (cse_209 ec55528_3449_1_188 cse_76_1 cse_119 cse_287) cse_147)) (cse_215 ec55528_3449_1_549 Bool.false (nat_lit 1717986918399) (cse_220 cse_49_1 cse_85 ec55528_3449_1_433 ec55528_3449_1_420 (cse_212 ec55528_3449_1_203 cse_49_1 cse_145 cse_279) (cse_209 ec55528_3449_1_197 cse_85 cse_135 cse_282) cse_70.2))) (cse_213 ec55528_3449_1_574 ec55528_3449_1_631 Bool.false Bool.false (cse_215 ec55528_3449_1_568 Bool.false (nat_lit 1717986918399) (cse_219 cse_43 cse_38_1 ec55528_3449_1_439 ec55528_3449_1_445 (cse_212 ec55528_3449_1_218 cse_43 cse_164 cse_276) (cse_209 ec55528_3449_1_224 cse_38_1 cse_168 cse_272) cse_65_1)) (cse_215 ec55528_3449_1_628 Bool.false (nat_lit 1717986918399) (cse_220 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_14_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg C)) cse_49_1 ec55528_3449_1_584 ec55528_3449_1_434 (cse_222 cse_14_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg C) ec55528_3449_1_458 ec55528_3449_1_471 (cse_212 ec55528_3449_1_247 cse_14_1 cse_172 cse_269) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_208 C ec55528_3449_1_471 (cse_209 ec55528_3449_1_261 C cse_176 cse_266))) (cse_209 ec55528_3449_1_203 cse_49_1 cse_145 cse_279) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule cse_14_1 C)))))) (cse_213 ec55528_3449_1_676 ec55528_3449_1_682 Bool.true Bool.true (cse_213 ec55528_3449_1_656 ec55528_3449_1_653 Bool.false Bool.true (cse_213 ec55528_3449_1_592 ec55528_3449_1_601 Bool.false Bool.false (cse_215 ec55528_3449_1_587 Bool.false (nat_lit 1717986918399) (cse_219 cse_38_1 cse_44 ec55528_3449_1_447 ec55528_3449_1_479 (cse_212 ec55528_3449_1_224 cse_38_1 cse_168 cse_272) (cse_209 ec55528_3449_1_277 cse_44 cse_181 cse_259) cse_241)) (cse_215 ec55528_3449_1_597 Bool.false (nat_lit 1717986918399) (cse_219 cse_44 cse_46 ec55528_3449_1_485 ec55528_3449_1_495 (cse_212 ec55528_3449_1_277 cse_44 cse_181 cse_259) (cse_218 cse_1_1 ec55528_3449_1_486 (nat_lit 4) cse_260) cse_167))) (cse_213 ec55528_3449_1_562 ec55528_3449_1_602 Bool.false Bool.true (cse_215 ec55528_3449_1_550 Bool.false (nat_lit 1638399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_208 cse_2 cse_15 ec55528_3449_1_475 ec55528_3449_1_357 (cse_221 C ec55528_3449_1_468 (nat_lit 1048576) (cse_212 ec55528_3449_1_261 C cse_176 cse_266)) (cse_209 ec55528_3449_1_77 cse_15 ec55528_3449_1_423 cse_299) (cse_30 C (cse_28 cse_1 ec55528_3449_1_266 cse_58)).1)) (cse_215 ec55528_3449_1_596 Bool.true (nat_lit 450359962737049599) (cse_217 cse_81_1 cse_60 ec55528_3449_1_408 ec55528_3449_1_512 (cse_221 cse_53_1 ec55528_3449_1_396 (nat_lit 65536) (cse_212 ec55528_3449_1_156 cse_53_1 cse_80 cse_291)) (cse_214 cse_21 ec55528_3449_1_100 ec55528_3449_1_388 ec55528_3449_1_328 (cse_209 ec55528_3449_1_112 cse_21 cse_49 cse_296) cse_312) cse_152)))) (cse_213 ec55528_3449_1_664 ec55528_3449_1_673 Bool.true Bool.true (cse_213 ec55528_3449_1_607 ec55528_3449_1_637 Bool.true Bool.false (cse_215 ec55528_3449_1_603 Bool.true (nat_lit 24) (cse_217 cse_92_1 cse_77 ec55528_3449_1_417 ec55528_3449_1_523 (cse_221 cse_76_1 ec55528_3449_1_407 (nat_lit 65536) (cse_212 ec55528_3449_1_188 cse_76_1 cse_119 cse_287)) (cse_214 cse_53_1 ec55528_3449_1_100 ec55528_3449_1_398 ec55528_3449_1_328 cse_295 cse_312) (cse_86 (cse_79_1 cse_140)))) (cse_215 ec55528_3449_1_633 Bool.false (nat_lit 450359962737049599) (cse_220 cse_33_1 cse_40_1 ec55528_3449_1_561 ec55528_3449_1_498 (cse_222 ec55528_3449_1_240 cse_21 ec55528_3449_1_473 ec55528_3449_1_383 (cse_212 ec55528_3449_1_268 ec55528_3449_1_240 cse_180 cse_263) (cse_212 ec55528_3449_1_112 cse_21 cse_49 cse_296)) (cse_209 ec55528_3449_1_296 cse_40_1 cse_187 cse_210) cse_139))) (cse_213 ec55528_3449_1_638 ec55528_3449_1_652 Bool.true Bool.true (cse_215 ec55528_3449_1_634 Bool.true (nat_lit 6871947673599) (cse_217 cse_75_1 cse_37_1 ec55528_3449_1_504 ec55528_3449_1_552 (cse_221 cse_40_1 ec55528_3449_1_497 (nat_lit 65536) (cse_212 ec55528_3449_1_296 cse_40_1 cse_187 cse_210)) (cse_214 cse_1_1 ec55528_3449_1_100 ec55528_3449_1_486 ec55528_3449_1_328 cse_260 cse_312) cse_127)) (cse_213 ec55528_3449_1_617 ec55528_3449_1_531 Bool.true Bool.true (cse_215 ec55528_3449_1_614 Bool.true (nat_lit 450359962737049599) (cse_217 ec55528_3449_1_107 ec55528_3449_1_401 ec55528_3449_1_331 ec55528_3449_1_554 (cse_212 ec55528_3449_1_4 ec55528_3449_1_107 ec55528_3449_1_157 cse_304) (cse_214 ec55528_3449_1_240 ec55528_3449_1_249 ec55528_3449_1_478 ec55528_3449_1_356 (cse_209 ec55528_3449_1_268 ec55528_3449_1_240 cse_180 cse_263) (cse_218 ec55528_3449_1_220 ec55528_3449_1_342 (nat_lit 1) (cse_209 ec55528_3449_1_49 ec55528_3449_1_220 ec55528_3449_1_256 cse_302))) ec55528_3449_1_691)) (cse_215 ec55528_3449_1_524 Bool.true (nat_lit 29514790517935282585574) (cse_217 ec55528_3449_1_103 cse_53_1 ec55528_3449_1_330 ec55528_3449_1_398 (cse_221 ec55528_3449_1_63 ec55528_3449_1_319 (nat_lit 18446744073709551616) (cse_212 (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2177807148294006166281820982530020697702400)) cse_307)) cse_295 cse_273))))))))))))))) ((by decide +kernel))))))
  filter_upwards [h] with B hB
  refine ⟨⟨I × Bool × Fin (4 * B),
    fun i x => (signedDigit (b.repr x i.1) i.2).val,
    fun i => coeff i.2 * b i.1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    generalize signedDigit (b.repr x i.1) i.2 = z
    fin_cases z <;> simp
  · simpa using hB.2.1
  · intro x hx
    refine sum_signedDigit_basis b (4 * B) x ?_
    intro i
    exact_mod_cast ((hx.coord i).trans_lt hB.1)
  · intro i
    rw [← sub_add_cancel ((B : ℝ) ^ 2) C, ← zsmul_eq_mul]
    refine WidthLE.of_coord fun j => le_trans ?_ hB.2.2
    change |(b.repr (_ • b _) j : ℝ)| ≤ _
    rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split
    · rw [smul_eq_mul, mul_one]
      exact_mod_cast coeff_abs i.2
    · simp

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.expansion_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.expansion_q846_oai
