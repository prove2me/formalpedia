-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9176_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:36:15.045924+00:00
-- url     : https://prove2.me/submissions/17fc9842-aca9-4d01-a50a-dea26dc61380

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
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
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_60.hex_52.Def_OAIQ847CP056

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

private theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

private theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

private theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

private theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

private theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

section
variable (b c : Nat) (slots : Slots b c)

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

private theorem L_bound (hx : 0 ≤ x) : 65536 * L b x < x + 1048576 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 17 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → 65536 ⋆ₗ L b x < x +ₗ (1048576 ⋆ₗ 1)) ∧
    (x ≤ 0 → 65536 ⋆ₗ L b x < (-ₗ x) +ₗ (1048576 ⋆ₗ 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.add, RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

theorem one_rule : (0 : ℝ) < 1 := by norm_num
theorem log_one_rule (b : Bool) : L b 1 = 0 := by simp [L_eq]

theorem sub_rule (x y : ℝ) : x - y = x +ₗ (-ₗ y) := sub_eq_add_neg x y

theorem mul_rules (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
    (x * y < 0 → L b (x * y) = L b x +ₗ L b y) := by
  have h (e : x * y ≠ 0) := L_mul (b := b) (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)

  exact ⟨mul_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg,
    mul_nonneg, mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_nonneg_of_nonpos_of_nonpos,
    fun p q => by simp [le_antisymm q p], fun p q => by simp [le_antisymm q p],
    fun p => h p.ne', fun p => h p.ne⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

private theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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

theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y

end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private theorem ec60404_4710_1_239 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec60404_4710_1_220 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec60404_4710_1_220

private theorem ec60404_4710_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec60404_4710_1_220 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_220

private theorem ec60404_4710_1_276 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s ec60404_4710_1_148 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_315 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_148 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_349 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_353 :
    ∀ (j : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast j) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add j ec60404_4710_1_197

private theorem ec60404_4710_1_360 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 → @LE.le Real Real.instLE ec60404_4710_1_232 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232

private theorem ec60404_4710_1_397 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast j)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast j)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_239 j hj

private theorem ec60404_4710_1_400 :
    ∀ (y : Real), @LE.le Real Real.instLE ec60404_4710_1_232 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_232 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec60404_4710_1_232

private theorem ec60404_4710_1_408 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s ec60404_4710_1_259 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_421 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_422 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_492 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_510 :
    ∀ (y : Real), @LT.lt Real Real.instLT ec60404_4710_1_365 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) y ec60404_4710_1_365) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew ec60404_4710_1_365

private theorem ec60404_4710_1_539 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 → @LE.le Real Real.instLE ec60404_4710_1_364 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364

private theorem ec60404_4710_1_691 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_360 R OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hr

private theorem ec60404_4710_1_697 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_773 :
    ∀ (j : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_133 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_365)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_133 j) ec60404_4710_1_365

private theorem ec60404_4710_1_804 :
    ∀ (j n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec60404_4710_1_730 j)

private theorem ec60404_4710_1_824 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_359 R) R Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec60404_4710_1_359 R Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_936 :
    ∀ (j : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_880 j)

private theorem ec60404_4710_1_1040 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_510 (ec60404_4710_1_133 j) (ec60404_4710_1_397 j hj).1

private theorem ec60404_4710_1_1046 :
    ∀ (D : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LT.lt Real Real.instLT (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)))))))))))))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)

private theorem ec60404_4710_1_1105 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_382) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_382 ec60404_4710_1_232 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_197)

private theorem ec60404_4710_1_1329 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_365 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_4710_1_365 ec60404_4710_1_232 Bool.false (nat_lit 1) ec60404_4710_1_252)

private theorem ec60404_4710_1_1350 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  fun (R : Real) ↦ ec60404_4710_1_349 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1351 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  fun (R : Real) ↦ ec60404_4710_1_352 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1356 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) ec60404_4710_1_148 (ec60404_4710_1_1170 R) :=
  fun (R : Real) ↦ ec60404_4710_1_276 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1404 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_539 (ec60404_4710_1_55 R) ec60404_4710_1_697 (ec60404_4710_1_400 R hr OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_1408 :
    ∀ (R : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_877 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) R)) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_877 R) R Bool.false (nat_lit 2) (nat_lit 0) (ec60404_4710_1_824 R)

private theorem ec60404_4710_1_1480 :
    @LE.le Real Real.instLE ec60404_4710_1_232 ec60404_4710_1_382 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_1105

private theorem ec60404_4710_1_1601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_168 ec60404_4710_1_1421 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1815 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) d t :=
  fun (R : Real) ↦ ec60404_4710_1_421 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1822 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (R : Real) ↦ ec60404_4710_1_472 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1823 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (R : Real) ↦ ec60404_4710_1_492 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1826 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) ec60404_4710_1_259 (ec60404_4710_1_1549 R) :=
  fun (R : Real) ↦ ec60404_4710_1_408 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1843 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec60404_4710_1_877 R) R Bool.false (nat_lit 2) (nat_lit 1) (ec60404_4710_1_824 R) (@Eq.refl Bool Bool.true)).1 (ec60404_4710_1_691 R hr)

private theorem ec60404_4710_1_1853 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1804 R)

private theorem ec60404_4710_1_1858 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1804 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1804 R)

private theorem ec60404_4710_1_1903 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1904 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_259 (ec60404_4710_1_1678 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1913 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1915 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1927 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1916 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1916 j)

private theorem ec60404_4710_1_1932 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1916 j)

private theorem ec60404_4710_1_1954 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 :=
  ec60404_4710_1_360 ec60404_4710_1_382 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec60404_4710_1_1480

private theorem ec60404_4710_1_1962 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (D : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_1966 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1968 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1971 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_259 (ec60404_4710_1_1737 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_1972 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1988 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_259 (ec60404_4710_1_1735 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1989 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (D : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2007 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) d t :=
  fun (D : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2012 :
    ∀ (D k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) (Nat.add k l) (Bool.or s t) :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1987 D)

private theorem ec60404_4710_1_2013 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2014 :
    ∀ (D : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1987 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1987 D)

private theorem ec60404_4710_1_2015 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1980 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2433 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_472 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2448 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_492 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2456 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_408 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2458 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) d t :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_421 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2463 :
    ∀ (D : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) (Nat.add k l) (Bool.or s t) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_2423 D R)

private theorem ec60404_4710_1_2465 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2423 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_2423 D R)

private theorem ec60404_4710_1_2666 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_250 R) :=
  fun (R : Real) ↦ ec60404_4710_1_336 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)

private theorem ec60404_4710_1_3096 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_631 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617

private theorem ec60404_4710_1_3329 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) ec60404_4710_1_148 (ec60404_4710_1_1279 R) :=
  fun (R : Real) ↦ ec60404_4710_1_1815 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R)

private theorem ec60404_4710_1_3411 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_148 (ec60404_4710_1_1250 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)

private theorem ec60404_4710_1_3514 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_148 (ec60404_4710_1_1459 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_2007 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)

private theorem ec60404_4710_1_3516 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_148 (ec60404_4710_1_1043 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)

private theorem ec60404_4710_1_3903 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) ec60404_4710_1_79 (ec60404_4710_1_1073 R) :=
  fun (R : Real) ↦ ec60404_4710_1_1815 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)

private theorem ec60404_4710_1_3921 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) ec60404_4710_1_148 (ec60404_4710_1_1354 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2458 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)

private theorem ec60404_4710_1_3946 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_79 (ec60404_4710_1_1013 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)

private theorem ec60404_4710_1_3959 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_79 ec60404_4710_1_776 :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)

private theorem ec60404_4710_1_4004 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_79 (ec60404_4710_1_1103 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_2007 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D)

private theorem ec60404_4710_1_4310 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) ec60404_4710_1_79 (ec60404_4710_1_634 D) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2458 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R)

private theorem ec60404_4710_1_4718 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (Nat.add ec60404_4710_1_696 ec60404_4710_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 (nat_lit 0) (ec60404_4710_1_249 ec60404_4710_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1599) (ec60404_4710_1_1601 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1599 ec60404_4710_1_696 ec60404_4710_1_1016 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1599 ec60404_4710_1_462 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1599 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1599) (ec60404_4710_1_1602 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1599 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_506 ec60404_4710_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1599 ec60404_4710_1_232 ec60404_4710_1_280 (nat_lit 69) (ec60404_4710_1_1601 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1599 ec60404_4710_1_1001 ec60404_4710_1_457 (nat_lit 100) (ec60404_4710_1_1602 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_4710_1_4731 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 ec60404_4710_1_130 ec60404_4710_1_4718 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_130 ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec60404_4710_1_4785 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1735 j) (ec60404_4710_1_712 ec60404_4710_1_1814) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1980 j)) (ec60404_4710_1_1972 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2013 j ec60404_4710_1_566 ec60404_4710_1_1814 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j)) ec60404_4710_1_1329) (ec60404_4710_1_2013 j ec60404_4710_1_855 ec60404_4710_1_1381 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_988 j) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (ec60404_4710_1_1040 j hj)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1980 j) (ec60404_4710_1_988 j) (ec60404_4710_1_807 j) ec60404_4710_1_718 ec60404_4710_1_1006 (ec60404_4710_1_1972 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1980 j) (ec60404_4710_1_133 j) ec60404_4710_1_501 ec60404_4710_1_551 ec60404_4710_1_500 (ec60404_4710_1_1968 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (ec60404_4710_1_1972 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j))) (ec60404_4710_1_773 j))))

private theorem ec60404_4710_1_4787 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_134 D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ ec60404_4710_1_422 (ec60404_4710_1_1737 D) (ec60404_4710_1_806 ec60404_4710_1_1730) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_134 D) (nat_lit 0) ec60404_4710_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1987 D)) (ec60404_4710_1_1962 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2012 D ec60404_4710_1_734 ec60404_4710_1_1730 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1987 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_2014 D) (ec60404_4710_1_1989 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D)) ec60404_4710_1_1329) (ec60404_4710_1_2012 D ec60404_4710_1_566 ec60404_4710_1_1370 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1987 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_968 D) (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2014 D) (ec60404_4710_1_1989 D (nat_lit 1) (ec60404_4710_1_968 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4004 D)) (ec60404_4710_1_510 (ec60404_4710_1_134 D) (ec60404_4710_1_239 D hd).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1987 D) (ec60404_4710_1_968 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_134 D) ec60404_4710_1_501) ec60404_4710_1_500 ec60404_4710_1_1143 (ec60404_4710_1_1962 D (nat_lit 1) (ec60404_4710_1_968 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4004 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1987 D) (ec60404_4710_1_134 D) ec60404_4710_1_501 ec60404_4710_1_772 ec60404_4710_1_619 (ec60404_4710_1_1989 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)) (ec60404_4710_1_1962 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_134 D) ec60404_4710_1_365))))

private theorem ec60404_4710_1_4788 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules D).2 (ec60404_4710_1_4787 D hd)

private theorem ec60404_4710_1_4790 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ ec60404_4710_1_539 (ec60404_4710_1_244 D) ec60404_4710_1_697 (ec60404_4710_1_400 (ec60404_4710_1_134 D) (ec60404_4710_1_4788 D hd) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_4805 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (ec60404_4710_1_1046 D R).1 (ec60404_4710_1_4787 D hd) (ec60404_4710_1_315 (ec60404_4710_1_1170 R) ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_877 R) (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1357 R)) (ec60404_4710_1_1351 R ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1357 R) ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_1357 R) ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1357 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1357 R)) (ec60404_4710_1_1350 R (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_2666 R)) (ec60404_4710_1_691 R hr))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1357 R) (ec60404_4710_1_3 R) (ec60404_4710_1_877 R) ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_1357 R) R ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1351 R (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_2666 R))) (ec60404_4710_1_1350 R ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)) (ec60404_4710_1_1408 R))))

private theorem ec60404_4710_1_4806 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R))) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (ec60404_4710_1_1046 D R).2.2.2.2.2.2.2.2.2.2.1 (ec60404_4710_1_4805 D hd R hr)

private theorem ec60404_4710_1_4820 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1678 j) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1916 j)) (ec60404_4710_1_1903 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1932 j ec60404_4710_1_734 ec60404_4710_1_1819 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_4785 j hj)) (ec60404_4710_1_1932 j ec60404_4710_1_855 ec60404_4710_1_1363 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 ec60404_4710_1_1954)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1916 j) (ec60404_4710_1_723 j) (ec60404_4710_1_880 j) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1916 j) (ec60404_4710_1_133 j) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1903 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_1903 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j))) (ec60404_4710_1_1915 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (ec60404_4710_1_353 j))))

private theorem ec60404_4710_1_4834 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) (Nat.add ec60404_4710_1_566 ec60404_4710_1_1777) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2463 D R ec60404_4710_1_566 ec60404_4710_1_1777 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2423 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2465 D R) (ec60404_4710_1_2433 D R (nat_lit 1) (ec60404_4710_1_244 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4310 D R)) (ec60404_4710_1_4790 D hd)) (ec60404_4710_1_2463 D R ec60404_4710_1_734 ec60404_4710_1_1390 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2423 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_2465 D R) (ec60404_4710_1_2433 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R)) (ec60404_4710_1_422 (ec60404_4710_1_1549 R) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1804 R)) (ec60404_4710_1_1823 R (nat_lit 1) (ec60404_4710_1_939 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3903 R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1853 R ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1804 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1858 R) (ec60404_4710_1_1822 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)) (ec60404_4710_1_1404 R hr)) (ec60404_4710_1_1853 R ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1804 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1858 R) (ec60404_4710_1_1822 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R)) ec60404_4710_1_4731) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1804 R) (ec60404_4710_1_376 R) (ec60404_4710_1_939 R) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1804 R) (ec60404_4710_1_55 R) ec60404_4710_1_130 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1823 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)) (ec60404_4710_1_1823 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R))) (ec60404_4710_1_1822 R (nat_lit 1) (ec60404_4710_1_939 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3903 R)) (ec60404_4710_1_1843 R hr)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_2423 D R) (ec60404_4710_1_1107 D R) (ec60404_4710_1_1241 D R) ec60404_4710_1_1033 ec60404_4710_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_2423 D R) (ec60404_4710_1_244 D) (ec60404_4710_1_939 R) ec60404_4710_1_500 ec60404_4710_1_619 (ec60404_4710_1_2448 D R (nat_lit 1) (ec60404_4710_1_244 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4310 D R)) (ec60404_4710_1_2448 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R))) (ec60404_4710_1_2433 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)) (ec60404_4710_1_4806 D hd R hr)))

private theorem ec60404_4710_1_4835 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_422 (ec60404_4710_1_2262 D R) ec60404_4710_1_2090 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) (nat_lit 0) ec60404_4710_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_2423 D R)) (ec60404_4710_1_2448 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_4834 D hd R hr)

private theorem ec60404_4710_1_4871 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4820 j hj

private theorem ec60404_4710_1_5180 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5191 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4871 j hj

private theorem ec60404_4710_1_5218 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).1

private theorem ec60404_4710_1_5236 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec60404_4710_1_923 m) ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec60404_4710_1_923 m) ec60404_4710_1_197

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5356 :
    ∀ (j m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))))))))))))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_936 j (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5432 :
    ∀ (j m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5466 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (ec60404_4710_1_5356 j m).1 (ec60404_4710_1_5191 j hj)

private theorem ec60404_4710_1_5505 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R)))))))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5432 j m (ec60404_4710_1_5175 D R)

private theorem ec60404_4710_1_5510 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5505 j D R m).1

private theorem ec60404_4710_1_5521 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5478 j D R m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5478 j D R m) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5478 j D R m)

private theorem ec60404_4710_1_5547 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5550 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5562 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_259 (ec60404_4710_1_5520 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5568 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5569 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5478 j D R m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5478 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5478 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5478 j D R m)).2.1

private theorem ec60404_4710_1_5581 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5592 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5544 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5608 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5636 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5505 j D R m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5693 :
    ∀ (j m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5867 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_148 (ec60404_4710_1_5503 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)

private theorem ec60404_4710_1_6003 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_79 (ec60404_4710_1_5373 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)

private theorem ec60404_4710_1_6605 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2421 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)

private theorem ec60404_4710_1_6606 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2421 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)

private theorem ec60404_4710_1_6607 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)

private theorem ec60404_4710_1_6608 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)

private theorem ec60404_4710_1_6609 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6610 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6611 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6614 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6615 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6616 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6617 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6619 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6604 j D R z m tiny)

private theorem ec60404_4710_1_6621 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) ec60404_4710_1_232 ec60404_4710_1_2488 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_2488) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6610 j D R z m tiny ec60404_4710_1_232 ec60404_4710_1_2488

private theorem ec60404_4710_1_6686 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_422 (ec60404_4710_1_5520 m) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5544 m)) (ec60404_4710_1_5568 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5581 m ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5218 m)) (ec60404_4710_1_5581 m ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)) ec60404_4710_1_1954) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5544 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5544 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_5568 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5568 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m))) (ec60404_4710_1_5550 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (ec60404_4710_1_5236 m))))

private theorem ec60404_4710_1_6687 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5466 j hj m (ec60404_4710_1_6686 m)

private theorem ec60404_4710_1_6694 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5358 j m) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5608 j m (ec60404_4710_1_6687 j hj m) (ec60404_4710_1_5693 j m)

private theorem ec60404_4710_1_6695 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ ec60404_4710_1_5510 j D R m (ec60404_4710_1_6694 j hj m) (ec60404_4710_1_4835 D hd R hr)

private theorem ec60404_4710_1_6699 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R))) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ ec60404_4710_1_5636 j D R m (ec60404_4710_1_6695 j D hj hd R hr m)

private theorem ec60404_4710_1_6701 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5478 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5478 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ ec60404_4710_1_5569 j D R m (ec60404_4710_1_5521 j D R m (ec60404_4710_1_6695 j D hj hd R hr m))

private theorem ec60404_4710_1_6747 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2405 (ec60404_4710_1_6597 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2405 (ec60404_4710_1_5502 m) (ec60404_4710_1_6597 j D R z m tiny) (ec60404_4710_1_6608 j D R z m tiny)

private theorem ec60404_4710_1_6807 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2350 (ec60404_4710_1_6594 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2350 (ec60404_4710_1_5395 m) (ec60404_4710_1_6594 j D R z m tiny) (ec60404_4710_1_6747 j D R z m tiny)

private theorem ec60404_4710_1_6860 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2324 (ec60404_4710_1_6571 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2324 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6571 j D R z m tiny) (ec60404_4710_1_6807 j D R z m tiny)

private theorem ec60404_4710_1_6861 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)) (ec60404_4710_1_5478 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2421 ec60404_4710_1_2324) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6605 j D R z m tiny ec60404_4710_1_2324 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6571 j D R z m tiny) (ec60404_4710_1_6807 j D R z m tiny)

private theorem ec60404_4710_1_6906 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2293 (ec60404_4710_1_6561 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2293 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6561 j D R z m tiny) (ec60404_4710_1_6860 j D R z m tiny)

private theorem ec60404_4710_1_6953 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2231 (ec60404_4710_1_6537 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2231 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6537 j D R z m tiny) (ec60404_4710_1_6906 j D R z m tiny)

private theorem ec60404_4710_1_6988 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2189 (ec60404_4710_1_6527 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2189 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6527 j D R z m tiny) (ec60404_4710_1_6953 j D R z m tiny)

private theorem ec60404_4710_1_7003 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2173 (ec60404_4710_1_6522 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2173 (ec60404_4710_1_5361 m) (ec60404_4710_1_6522 j D R z m tiny) (ec60404_4710_1_6988 j D R z m tiny)

private theorem ec60404_4710_1_7016 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2126 (ec60404_4710_1_6518 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2126 (ec60404_4710_1_5353 m) (ec60404_4710_1_6518 j D R z m tiny) (ec60404_4710_1_7003 j D R z m tiny)

private theorem ec60404_4710_1_7029 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2091 (ec60404_4710_1_6512 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2091 (ec60404_4710_1_5290 m) (ec60404_4710_1_6512 j D R z m tiny) (ec60404_4710_1_7016 j D R z m tiny)

private theorem ec60404_4710_1_7044 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_2027 (ec60404_4710_1_6509 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_2027 (ec60404_4710_1_4896 z) (ec60404_4710_1_6509 j D R z m tiny) (ec60404_4710_1_7029 j D R z m tiny)

private theorem ec60404_4710_1_7054 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1976 (ec60404_4710_1_6496 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1976 (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_6496 j D R z m tiny) (ec60404_4710_1_7044 j D R z m tiny)

private theorem ec60404_4710_1_7059 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1928 (ec60404_4710_1_6488 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1928 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6488 j D R z m tiny) (ec60404_4710_1_7054 j D R z m tiny)

private theorem ec60404_4710_1_7102 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5204 D R)) ec60404_4710_1_2572 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R))) (Nat.add ec60404_4710_1_3260 ec60404_4710_1_2572) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6615 j D R z m tiny (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R) ec60404_4710_1_3260 ec60404_4710_1_2572 (ec60404_4710_1_6606 j D R z m tiny ec60404_4710_1_1928 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6488 j D R z m tiny) (ec60404_4710_1_7054 j D R z m tiny))

private theorem ec60404_4710_1_7129 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1897 (ec60404_4710_1_6483 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1897 (ec60404_4710_1_5360 m) (ec60404_4710_1_6483 j D R z m tiny) (ec60404_4710_1_7059 j D R z m tiny)

private theorem ec60404_4710_1_7198 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1812 (ec60404_4710_1_6478 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1812 (ec60404_4710_1_5461 m) (ec60404_4710_1_6478 j D R z m tiny) (ec60404_4710_1_7129 j D R z m tiny)

private theorem ec60404_4710_1_7262 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1788 (ec60404_4710_1_6470 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1788 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6470 j D R z m tiny) (ec60404_4710_1_7198 j D R z m tiny)

private theorem ec60404_4710_1_7309 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1721 (ec60404_4710_1_6415 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1721 (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_6415 j D R z m tiny) (ec60404_4710_1_7262 j D R z m tiny)

private theorem ec60404_4710_1_7357 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1668 (ec60404_4710_1_6412 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1668 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6412 j D R z m tiny) (ec60404_4710_1_7309 j D R z m tiny)

private theorem ec60404_4710_1_7410 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1569 (ec60404_4710_1_6291 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1569 (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_6291 j D R z m) (ec60404_4710_1_7357 j D R z m tiny)

private theorem ec60404_4710_1_7447 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1537 (ec60404_4710_1_6242 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1537 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6242 j D R z m) (ec60404_4710_1_7410 j D R z m tiny)

private theorem ec60404_4710_1_7487 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1481 (ec60404_4710_1_6220 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1481 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6220 j D R z m) (ec60404_4710_1_7447 j D R z m tiny)

private theorem ec60404_4710_1_7533 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1431 (ec60404_4710_1_6173 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1431 (ec60404_4710_1_5382 m) (ec60404_4710_1_6173 j D R z m) (ec60404_4710_1_7487 j D R z m tiny)

private theorem ec60404_4710_1_7576 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1361 (ec60404_4710_1_6140 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1361 (ec60404_4710_1_5321 m) (ec60404_4710_1_6140 j D R z m) (ec60404_4710_1_7533 j D R z m tiny)

private theorem ec60404_4710_1_7616 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1341 (ec60404_4710_1_6117 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1341 (ec60404_4710_1_5231 m) (ec60404_4710_1_6117 j D R z m) (ec60404_4710_1_7576 j D R z m tiny)

private theorem ec60404_4710_1_7650 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1284 (ec60404_4710_1_6072 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1284 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6072 j D R z m) (ec60404_4710_1_7616 j D R z m tiny)

private theorem ec60404_4710_1_7680 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1232 (ec60404_4710_1_6057 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1232 (ec60404_4710_1_4948 z) (ec60404_4710_1_6057 j D R z m) (ec60404_4710_1_7650 j D R z m tiny)

private theorem ec60404_4710_1_7707 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1162 (ec60404_4710_1_6043 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1162 (ec60404_4710_1_4928 z) (ec60404_4710_1_6043 j D R z m) (ec60404_4710_1_7680 j D R z m tiny)

private theorem ec60404_4710_1_7741 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1112 (ec60404_4710_1_6024 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1112 (ec60404_4710_1_111 z) (ec60404_4710_1_6024 j D R z m) (ec60404_4710_1_7707 j D R z m tiny)

private theorem ec60404_4710_1_7776 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1060 (ec60404_4710_1_5976 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1060 (ec60404_4710_1_5387 z m) (ec60404_4710_1_5976 j D R m) (ec60404_4710_1_7741 j D R z m tiny)

private theorem ec60404_4710_1_7813 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_1009 (ec60404_4710_1_5956 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_1009 ec60404_4710_1_1080 (ec60404_4710_1_5956 j D R m) (ec60404_4710_1_7776 j D R z m tiny)

private theorem ec60404_4710_1_7851 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_956 (ec60404_4710_1_5906 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_956 (ec60404_4710_1_5332 m) (ec60404_4710_1_5906 j D R m) (ec60404_4710_1_7813 j D R z m tiny)

private theorem ec60404_4710_1_7889 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_886 (ec60404_4710_1_5863 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_886 (ec60404_4710_1_5224 m) (ec60404_4710_1_5863 j D R m) (ec60404_4710_1_7851 j D R z m tiny)

private theorem ec60404_4710_1_7919 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_821 (ec60404_4710_1_5837 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_821 ec60404_4710_1_135 (ec60404_4710_1_5837 j D R m) (ec60404_4710_1_7889 j D R z m tiny)

private theorem ec60404_4710_1_7950 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_728 (ec60404_4710_1_5787 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_728 (ec60404_4710_1_5232 m) (ec60404_4710_1_5787 j D R m) (ec60404_4710_1_7919 j D R z m tiny)

private theorem ec60404_4710_1_7986 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_628 (ec60404_4710_1_5755 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_628 ec60404_4710_1_130 (ec60404_4710_1_5755 j D R m) (ec60404_4710_1_7950 j D R z m tiny)

private theorem ec60404_4710_1_8026 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_519 (ec60404_4710_1_5711 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_519 ec60404_4710_1_1001 (ec60404_4710_1_5711 j D R m) (ec60404_4710_1_7986 j D R z m tiny)

private theorem ec60404_4710_1_8058 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_331 (ec60404_4710_1_5622 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_331 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5622 j D R m) (ec60404_4710_1_8026 j D R z m tiny)

private theorem ec60404_4710_1_8060 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5204 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2421 ec60404_4710_1_331) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6606 j D R z m tiny ec60404_4710_1_331 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5622 j D R m) (ec60404_4710_1_8026 j D R z m tiny)

private theorem ec60404_4710_1_8100 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)) (ec60404_4710_1_5528 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2421 ec60404_4710_1_195) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6605 j D R z m tiny ec60404_4710_1_195 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1097 (ec60404_4710_1_8058 j D R z m tiny)

private theorem ec60404_4710_1_8101 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5528 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2421 ec60404_4710_1_195) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6606 j D R z m tiny ec60404_4710_1_195 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1097 (ec60404_4710_1_8058 j D R z m tiny)

private theorem ec60404_4710_1_8103 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_195 ec60404_4710_1_1097 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_195 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1097 (ec60404_4710_1_8058 j D R z m tiny)

private theorem ec60404_4710_1_8137 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny) ec60404_4710_1_87 ec60404_4710_1_689 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6607 j D R z m tiny ec60404_4710_1_87 ec60404_4710_1_364 ec60404_4710_1_689 (ec60404_4710_1_8103 j D R z m tiny)

private theorem ec60404_4710_1_8140 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5528 j D R m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_2561) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6609 j D R z m tiny (ec60404_4710_1_5528 j D R m) ec60404_4710_1_2561 (nat_lit 65536) (ec60404_4710_1_8101 j D R z m tiny)

private theorem ec60404_4710_1_8168 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) ec60404_4710_1_2421 (ec60404_4710_1_6601 j D R z m tiny)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2421 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6605 j D R z m tiny (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2571140102700230607761297232515189091459812853107974618251264400)) (ec60404_4710_1_8137 j D R z m tiny)

private theorem ec60404_4710_1_8173 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (ec60404_4710_1_5533 j D R m) ec60404_4710_1_3957 → @LT.lt Real Real.instLT (ec60404_4710_1_5596 j D R m) (ec60404_4710_1_5533 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_2573 ec60404_4710_1_3957) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6619 j D R z m tiny (ec60404_4710_1_5596 j D R m) (ec60404_4710_1_5533 j D R m) ec60404_4710_1_2573 ec60404_4710_1_3957 (ec60404_4710_1_8140 j D R z m tiny)

private theorem ec60404_4710_1_8201 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2488) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6621 j D R z m tiny (nat_lit 1048576) (ec60404_4710_1_8168 j D R z m tiny)

private theorem ec60404_4710_1_8387 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5478 j D R m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3444 ec60404_4710_1_2520) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6611 j D R z m tiny (ec60404_4710_1_5478 j D R m) ec60404_4710_1_379 ec60404_4710_1_3444 ec60404_4710_1_2520 (ec60404_4710_1_6861 j D R z m tiny) (ec60404_4710_1_8201 j D R z m tiny)

private theorem ec60404_4710_1_8552 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R))) (Nat.add ec60404_4710_1_3260 ec60404_4710_1_2572) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7102 j D R z m tiny (ec60404_4710_1_8060 j D R z m tiny)

private theorem ec60404_4710_1_8566 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6604 j D R z m tiny) (ec60404_4710_1_5528 j D R m) ec60404_4710_1_2557 → @Eq Real (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_3908 ec60404_4710_1_2557) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6616 j D R z m tiny (ec60404_4710_1_5527 j D R m) (ec60404_4710_1_5528 j D R m) ec60404_4710_1_3908 ec60404_4710_1_2557 (ec60404_4710_1_8552 j D R z m tiny)

private theorem ec60404_4710_1_8900 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5596 j D R m) (ec60404_4710_1_5533 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_2573 ec60404_4710_1_3957) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8173 j D R z m tiny (ec60404_4710_1_8387 j D R z m tiny)

private theorem ec60404_4710_1_8909 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_2573 ec60404_4710_1_3957) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8900 j D R z m tiny (ec60404_4710_1_6701 j D hj hd R hr m)

private theorem ec60404_4710_1_8914 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_4710_1_4274) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6614 j D R z m tiny ec60404_4710_1_4274 Bool.true (nat_lit 99) (ec60404_4710_1_8909 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_8945 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_3908 ec60404_4710_1_2557) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8566 j D R z m tiny (ec60404_4710_1_8100 j D R z m tiny)

private theorem ec60404_4710_1_8957 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_3908 ec60404_4710_1_2557) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8945 j D R z m tiny (ec60404_4710_1_6699 j D hj hd R hr m)

private theorem ec60404_4710_1_8965 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 6553599)) ec60404_4710_1_4227) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6614 j D R z m tiny ec60404_4710_1_4227 Bool.false (nat_lit 6553599) (ec60404_4710_1_8957 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_8971 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) ec60404_4710_1_4282 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_4234 ec60404_4710_1_4282) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6617 j D R z m tiny ec60404_4710_1_4234 ec60404_4710_1_4282 Bool.false Bool.true (ec60404_4710_1_8965 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_9176_q847_oai :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6604 j D R z m tiny) (Nat.add ec60404_4710_1_4234 ec60404_4710_1_4282) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8971 j D hj hd R hr z m tiny (ec60404_4710_1_8914 j D hj hd R hr z m tiny)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9176_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9176_q847_oai
