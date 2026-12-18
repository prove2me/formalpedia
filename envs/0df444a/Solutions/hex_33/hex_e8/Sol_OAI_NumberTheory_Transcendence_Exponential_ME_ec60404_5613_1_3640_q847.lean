-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3640_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:49:42.287481+00:00
-- url     : https://prove2.me/submissions/97239a84-3036-40b1-8e43-c5a9f80c0a46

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
import Definitions.hex_ce.hex_65.Def_OAIQ847CP057
import Theorems.hex_d5.hex_a9.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_5613_1_3488_q847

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

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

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

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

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

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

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

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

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

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl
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

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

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

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

theorem npowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n ⋆ₗ L b x) ∧
    (0 ≤ x → x ≤ 0 → x ^ n = 0) :=
  ⟨fun p => pow_nonneg p n, fun p => pow_pos p n, npowLog b x n,
    fun p q => by rw [le_antisymm q p, zero_pow (show 0 < n from Nat.le_of_ble_eq_true hn).ne']⟩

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

theorem powEven (k : ℕ) : Even (k + k) := ⟨_, rfl⟩

theorem powEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.pow_nonneg x, fun h => lt_of_le_of_ne (hn.pow_nonneg x) (pow_ne_zero n h.ne).symm⟩

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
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

theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

theorem reflex (a : ℝ) : a ≤ a := le_refl _
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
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

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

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
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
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

section

section
variable (P : Prop) (a b : ℝ)

theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
end

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private theorem ec60404_5613_1_58 :
    ∀ (i : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_54 i) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) c :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_61 :
    ∀ (i : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_69 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_5613_1_39 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_5613_1_39

private theorem ec60404_5613_1_72 :
    ∀ (i : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_81 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec60404_5613_1_83 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec60404_5613_1_97 :
    ∀ (i : Nat), @Eq Real (ec60404_5613_1_54 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_110 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec60404_5613_1_81 (nat_lit 64)

private theorem ec60404_5613_1_111 :
    ∀ (i : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_112 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec60404_5613_1_64 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_5613_1_64) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_5613_1_64) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec60404_5613_1_64

private theorem ec60404_5613_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec60404_5613_1_64) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec60404_5613_1_64 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_5613_1_64

private theorem ec60404_5613_1_120 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec60404_5613_1_92 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec60404_5613_1_92) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec60404_5613_1_92

private theorem ec60404_5613_1_121 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec60404_5613_1_83 (nat_lit 0)

private theorem ec60404_5613_1_131 :
    @Eq Real ec60404_5613_1_127 ec60404_5613_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec60404_5613_1_127

private theorem ec60404_5613_1_133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s ec60404_5613_1_63 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_138 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_155 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec60404_5613_1_71 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s ec60404_5613_1_71 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_162 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_195 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec60404_5613_1_128 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_200 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_130) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec60404_5613_1_130 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec60404_5613_1_130

private theorem ec60404_5613_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_202 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec60404_5613_1_130

private theorem ec60404_5613_1_203 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_5613_1_150 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_207 :
    ∀ (y : Real), @LT.lt Real Real.instLT ec60404_5613_1_171 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) y ec60404_5613_1_171) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew ec60404_5613_1_171

private theorem ec60404_5613_1_209 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_213 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_130), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 s ec60404_5613_1_130 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_5613_1_130

private theorem ec60404_5613_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_223 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_227 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_5613_1_130

private theorem ec60404_5613_1_229 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_230 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_237 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec60404_5613_1_169 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec60404_5613_1_169 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec60404_5613_1_169

private theorem ec60404_5613_1_238 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s ec60404_5613_1_150 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_244 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_5613_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_5613_1_130

private theorem ec60404_5613_1_245 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s ec60404_5613_1_128 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_252 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_186 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_186 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_186))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_186 → @LE.le Real Real.instLE ec60404_5613_1_186 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_5613_1_186

private theorem ec60404_5613_1_257 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_259 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec60404_5613_1_189 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_262 :
    ∀ (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec60404_5613_1_53 d) ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_53 d) ec60404_5613_1_127) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec60404_5613_1_53 d) ec60404_5613_1_127

private theorem ec60404_5613_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_280 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s ec60404_5613_1_189 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_286 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_306 :
    ∀ (i : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i : Nat) ↦ ec60404_5613_1_61 i ec60404_5613_1_127

private theorem ec60404_5613_1_317 :
    @LE.le Real Real.instLE ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_5613_1_328 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_170 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_5613_1_336 :
    ∀ (i : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_54 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_171)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_5613_1_54 i) ec60404_5613_1_171

private theorem ec60404_5613_1_340 :
    ∀ (K : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_52 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_171)) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_5613_1_52 K) ec60404_5613_1_171

private theorem ec60404_5613_1_408 :
    ∀ (d : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_401 d) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) c :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_409 :
    ∀ (d : Nat), @Eq Real (ec60404_5613_1_401 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_414 :
    ∀ (d : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_423 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_451 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_207 (ec60404_5613_1_54 i) (ec60404_5613_1_112 i hi).1

private theorem ec60404_5613_1_452 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_207 (ec60404_5613_1_52 K) (ec60404_5613_1_112 K hk).1

private theorem ec60404_5613_1_470 :
    @Eq Real ec60404_5613_1_171 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_5613_1_171 ec60404_5613_1_127 Bool.false (nat_lit 1) ec60404_5613_1_113

private theorem ec60404_5613_1_496 :
    ∀ (d : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) c) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_401 d) ec60404_5613_1_127

private theorem ec60404_5613_1_554 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_5613_1_426) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_5613_1_127)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_5613_1_426 ec60404_5613_1_127 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_5613_1_566 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_5613_1_171 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_470

private theorem ec60404_5613_1_635 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 ec60404_5613_1_63 ec60404_5613_1_595 :=
  ec60404_5613_1_133 ec60404_5613_1_595

private theorem ec60404_5613_1_636 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_63 d) :=
  ec60404_5613_1_145 ec60404_5613_1_595

private theorem ec60404_5613_1_637 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_63 d) :=
  ec60404_5613_1_140 ec60404_5613_1_595

private theorem ec60404_5613_1_648 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608

private theorem ec60404_5613_1_650 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604

private theorem ec60404_5613_1_652 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607 ec60404_5613_1_59 ec60404_5613_1_607 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607

private theorem ec60404_5613_1_653 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 ec60404_5613_1_96 ec60404_5613_1_608 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608

private theorem ec60404_5613_1_654 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) ec60404_5613_1_150 (ec60404_5613_1_589 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_589 d)

private theorem ec60404_5613_1_655 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_589 d)

private theorem ec60404_5613_1_656 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607

private theorem ec60404_5613_1_658 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604 ec60404_5613_1_76 ec60404_5613_1_604 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604

private theorem ec60404_5613_1_659 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607

private theorem ec60404_5613_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608

private theorem ec60404_5613_1_664 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) d_1 t :=
  fun (d : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_589 d)

private theorem ec60404_5613_1_665 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604

private theorem ec60404_5613_1_666 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_589 d)

private theorem ec60404_5613_1_670 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_5613_1_662 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_5613_1_662 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_5613_1_662

private theorem ec60404_5613_1_672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_5613_1_657

private theorem ec60404_5613_1_673 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_661 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_661 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_661 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_661 d)

private theorem ec60404_5613_1_674 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_5613_1_662

private theorem ec60404_5613_1_677 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_662 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_5613_1_662 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_5613_1_662

private theorem ec60404_5613_1_679 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_5613_1_657

private theorem ec60404_5613_1_722 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_663 d)

private theorem ec60404_5613_1_729 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d) d_1 t :=
  fun (d : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_663 d)

private theorem ec60404_5613_1_730 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_130 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_244 (ec60404_5613_1_647 d)

private theorem ec60404_5613_1_731 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d) d_1 t :=
  fun (d : Nat) ↦ ec60404_5613_1_227 (ec60404_5613_1_647 d)

private theorem ec60404_5613_1_734 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d) ec60404_5613_1_150 (ec60404_5613_1_663 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_663 d)

private theorem ec60404_5613_1_741 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d) ec60404_5613_1_130 (ec60404_5613_1_647 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_213 (ec60404_5613_1_647 d)

private theorem ec60404_5613_1_745 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_130 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_202 (ec60404_5613_1_647 d)

private theorem ec60404_5613_1_746 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_663 d)

private theorem ec60404_5613_1_749 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_727 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_727 d)

private theorem ec60404_5613_1_754 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_727 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_727 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_727 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_727 d)

private theorem ec60404_5613_1_775 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) d t :=
  fun (i : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_780 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  fun (i : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_782 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  fun (i : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_787 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) ec60404_5613_1_150 (ec60404_5613_1_695 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_800 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_783 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_783 i)

private theorem ec60404_5613_1_802 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_783 i)

private theorem ec60404_5613_1_809 :
    @LE.le Real Real.instLE ec60404_5613_1_176 ec60404_5613_1_426 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_5613_1_426 ec60404_5613_1_176 ec60404_5613_1_554

private theorem ec60404_5613_1_863 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_862 i K d B) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_5613_1_862 i K d B)

private theorem ec60404_5613_1_872 :
    ∀ (i K d : Nat) (B x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_862 i K d B) → @LE.le Real Real.instLE x (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_5613_1_862 i K d B)

private theorem ec60404_5613_1_873 :
    ∀ (i K d : Nat) (B x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_862 i K d B) → @LE.le Real Real.instLE y (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_5613_1_862 i K d B)

private theorem ec60404_5613_1_874 :
    ∀ (i K d : Nat) (B c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) → @LT.lt Real Real.instLT (ec60404_5613_1_862 i K d B) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B)

private theorem ec60404_5613_1_876 :
    ∀ (i K d : Nat) (B x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_5613_1_862 i K d B) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_5613_1_862 i K d B)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_5613_1_862 i K d B)) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_5613_1_862 i K d B) (nat_lit 1048576)

private theorem ec60404_5613_1_877 :
    ∀ (i K d : Nat) (B : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) n x → @LT.lt Real Real.instLT (ec60404_5613_1_862 i K d B) x :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_5613_1_862 i K d B)

private theorem ec60404_5613_1_878 :
    ∀ (i K d : Nat) (B : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_5613_1_862 i K d B)

private theorem ec60404_5613_1_981 :
    ∀ (i K d : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_162 (ec60404_5613_1_941 i K d B)

private theorem ec60404_5613_1_983 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_161 (ec60404_5613_1_941 i K d B)

private theorem ec60404_5613_1_984 :
    ∀ (i K d : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_139 (ec60404_5613_1_941 i K d B)

private theorem ec60404_5613_1_1107 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 ec60404_5613_1_15 ec60404_5613_1_309 :=
  ec60404_5613_1_151 ec60404_5613_1_595 ec60404_5613_1_15 ec60404_5613_1_426 ec60404_5613_1_309 ec60404_5613_1_635

private theorem ec60404_5613_1_1111 :
    ∀ (i K d : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_229 (ec60404_5613_1_1079 i K d B)

private theorem ec60404_5613_1_1116 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_245 (ec60404_5613_1_1079 i K d B)

private theorem ec60404_5613_1_1118 :
    ∀ (i K d : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_219 (ec60404_5613_1_1079 i K d B)

private theorem ec60404_5613_1_1121 :
    ∀ (i K d : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) d_1 t :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_223 (ec60404_5613_1_1079 i K d B)

private theorem ec60404_5613_1_1122 :
    ∀ (i K d : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1119 i K d B) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_1119 i K d B)

private theorem ec60404_5613_1_1123 :
    ∀ (i K d : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_1119 i K d B)

private theorem ec60404_5613_1_1130 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) ec60404_5613_1_63 ec60404_5613_1_489 :=
  fun (d : Nat) ↦ ec60404_5613_1_664 d ec60404_5613_1_63 (ec60404_5613_1_53 d) ec60404_5613_1_489 (ec60404_5613_1_654 d)

private theorem ec60404_5613_1_1134 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607 ec60404_5613_1_43 ec60404_5613_1_313 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607 ec60404_5613_1_43 ec60404_5613_1_445 ec60404_5613_1_313 ec60404_5613_1_652

private theorem ec60404_5613_1_1138 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604 ec60404_5613_1_12 ec60404_5613_1_295 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604 ec60404_5613_1_12 ec60404_5613_1_445 ec60404_5613_1_295 ec60404_5613_1_658

private theorem ec60404_5613_1_1140 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 ec60404_5613_1_51 ec60404_5613_1_285 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 ec60404_5613_1_51 ec60404_5613_1_445 ec60404_5613_1_285 ec60404_5613_1_653

private theorem ec60404_5613_1_1235 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d) ec60404_5613_1_63 (ec60404_5613_1_573 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_729 d ec60404_5613_1_63 (ec60404_5613_1_53 d) (ec60404_5613_1_573 d) (ec60404_5613_1_734 d)

private theorem ec60404_5613_1_1236 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d) ec60404_5613_1_94 (ec60404_5613_1_570 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_731 d ec60404_5613_1_94 (ec60404_5613_1_53 d) (ec60404_5613_1_570 d) (ec60404_5613_1_741 d)

private theorem ec60404_5613_1_1277 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) ec60404_5613_1_63 (ec60404_5613_1_454 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_775 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)

private theorem ec60404_5613_1_1312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_76 (nat_lit 1)) :=
  ec60404_5613_1_650 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_5613_1_1138

private theorem ec60404_5613_1_1339 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) ec60404_5613_1_15 ec60404_5613_1_309 :=
  fun (d : Nat) ↦ ec60404_5613_1_664 d ec60404_5613_1_15 ec60404_5613_1_171 ec60404_5613_1_309 (ec60404_5613_1_1130 d)

private theorem ec60404_5613_1_1361 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_540 K d B) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_873 i K d B (ec60404_5613_1_610 i) (ec60404_5613_1_540 K d B) (ec60404_5613_1_863 i K d B)

private theorem ec60404_5613_1_1362 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_610 i) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_872 i K d B (ec60404_5613_1_610 i) (ec60404_5613_1_540 K d B) (ec60404_5613_1_863 i K d B)

private theorem ec60404_5613_1_1402 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d) ec60404_5613_1_22 (ec60404_5613_1_461 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_731 d ec60404_5613_1_22 ec60404_5613_1_127 (ec60404_5613_1_461 d) (ec60404_5613_1_1236 d)

private theorem ec60404_5613_1_1403 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_663 d) ec60404_5613_1_15 (ec60404_5613_1_458 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_729 d ec60404_5613_1_15 ec60404_5613_1_127 (ec60404_5613_1_458 d) (ec60404_5613_1_1235 d)

private theorem ec60404_5613_1_1405 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_5613_1_130 (ec60404_5613_1_647 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_130 ec60404_5613_1_22) :=
  fun (d : Nat) ↦ ec60404_5613_1_730 d ec60404_5613_1_22 ec60404_5613_1_127 (ec60404_5613_1_461 d) (ec60404_5613_1_1236 d)

private theorem ec60404_5613_1_1416 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) ec60404_5613_1_15 ec60404_5613_1_357 :=
  fun (i : Nat) ↦ ec60404_5613_1_775 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)

private theorem ec60404_5613_1_1449 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B) ec60404_5613_1_34 ec60404_5613_1_269 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_138 (ec60404_5613_1_941 i K d B) ec60404_5613_1_34 (ec60404_5613_1_862 i K d B) ec60404_5613_1_269 (ec60404_5613_1_983 i K d B)

private theorem ec60404_5613_1_1493 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_477 d B) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_873 i K d B (ec60404_5613_1_109 K) (ec60404_5613_1_477 d B) (ec60404_5613_1_1361 i K d B)

private theorem ec60404_5613_1_1504 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_526 i) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_873 i K d B ec60404_5613_1_179 (ec60404_5613_1_526 i) (ec60404_5613_1_1362 i K d B)

private theorem ec60404_5613_1_1538 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_85 ec60404_5613_1_583 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1121 i K d B ec60404_5613_1_85 (ec60404_5613_1_862 i K d B) ec60404_5613_1_583 (ec60404_5613_1_1116 i K d B)

private theorem ec60404_5613_1_1606 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_54 i)) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ (ec60404_5613_1_876 i K d B (ec60404_5613_1_54 i) (ec60404_5613_1_873 i K d B ec60404_5613_1_446 (ec60404_5613_1_108 i) (ec60404_5613_1_1504 i K d B))).1

private theorem ec60404_5613_1_1609 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_31 ec60404_5613_1_292 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1121 i K d B ec60404_5613_1_31 ec60404_5613_1_426 ec60404_5613_1_292 (ec60404_5613_1_1538 i K d B)

private theorem ec60404_5613_1_1668 :
    @LT.lt Real Real.instLT ec60404_5613_1_473 ec60404_5613_1_178 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 (Nat.add ec60404_5613_1_267 ec60404_5613_1_198) ec60404_5613_1_473 ec60404_5613_1_178 (Nat.mul (nat_lit 10) ec60404_5613_1_226) (Nat.mul (nat_lit 7) ec60404_5613_1_153) (ec60404_5613_1_679 ec60404_5613_1_445 ec60404_5613_1_226 (nat_lit 10) (ec60404_5613_1_648 ec60404_5613_1_51 ec60404_5613_1_445 ec60404_5613_1_285 ec60404_5613_1_653)) (ec60404_5613_1_672 ec60404_5613_1_127 ec60404_5613_1_153 (nat_lit 7) (ec60404_5613_1_660 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_5613_1_1140)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_5613_1_657 ec60404_5613_1_482 ec60404_5613_1_173 ec60404_5613_1_267 ec60404_5613_1_198 (ec60404_5613_1_672 ec60404_5613_1_445 ec60404_5613_1_215 (nat_lit 100) (ec60404_5613_1_660 ec60404_5613_1_51 ec60404_5613_1_445 ec60404_5613_1_285 ec60404_5613_1_653)) (ec60404_5613_1_679 ec60404_5613_1_127 ec60404_5613_1_142 (nat_lit 70) (ec60404_5613_1_648 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_5613_1_1140)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_5613_1_1669 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_426 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 (Nat.add ec60404_5613_1_321 ec60404_5613_1_413) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_426 (nat_lit 0) ec60404_5613_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_5613_1_634) (ec60404_5613_1_637 ec60404_5613_1_15 ec60404_5613_1_426 ec60404_5613_1_309 ec60404_5613_1_635) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_5613_1_634 ec60404_5613_1_321 ec60404_5613_1_413 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_5613_1_634 ec60404_5613_1_192 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_5613_1_634 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_5613_1_634) (ec60404_5613_1_636 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_5613_1_1107) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_5613_1_634 ec60404_5613_1_176 ec60404_5613_1_426 ec60404_5613_1_191 ec60404_5613_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_5613_1_634 ec60404_5613_1_127 ec60404_5613_1_156 (nat_lit 2) (ec60404_5613_1_637 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_5613_1_1107)) (ec60404_5613_1_636 ec60404_5613_1_15 ec60404_5613_1_426 ec60404_5613_1_309 ec60404_5613_1_635) ec60404_5613_1_554))

private theorem ec60404_5613_1_1677 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_445 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_5613_1_59 ec60404_5613_1_607 (Nat.add ec60404_5613_1_327 ec60404_5613_1_447) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_445 (nat_lit 0) (ec60404_5613_1_116 ec60404_5613_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_5613_1_649) (ec60404_5613_1_659 ec60404_5613_1_43 ec60404_5613_1_445 ec60404_5613_1_313 ec60404_5613_1_652) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_5613_1_649 ec60404_5613_1_327 ec60404_5613_1_447 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_5613_1_649 ec60404_5613_1_194 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_5613_1_649 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_5613_1_649) (ec60404_5613_1_656 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_5613_1_1134) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_5613_1_649 ec60404_5613_1_177 ec60404_5613_1_482 ec60404_5613_1_218 ec60404_5613_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_5613_1_649 ec60404_5613_1_127 ec60404_5613_1_160 (nat_lit 69) (ec60404_5613_1_659 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_5613_1_1134)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_5613_1_649 ec60404_5613_1_445 ec60404_5613_1_208 (nat_lit 100) (ec60404_5613_1_656 ec60404_5613_1_43 ec60404_5613_1_445 ec60404_5613_1_313 ec60404_5613_1_652)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_5613_1_1683 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec60404_5613_1_445) :=
  ec60404_5613_1_83 (nat_lit 1) ec60404_5613_1_127 ec60404_5613_1_445 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604 (Nat.add ec60404_5613_1_497 ec60404_5613_1_318) ec60404_5613_1_127 ec60404_5613_1_467 ec60404_5613_1_159 (Nat.mul (nat_lit 2) ec60404_5613_1_197) ec60404_5613_1_1312 (ec60404_5613_1_674 ec60404_5613_1_445 ec60404_5613_1_197 (nat_lit 2) (ec60404_5613_1_665 ec60404_5613_1_12 ec60404_5613_1_445 ec60404_5613_1_295 ec60404_5613_1_658)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_5613_1_662 ec60404_5613_1_497 ec60404_5613_1_318 Bool.true Bool.true (ec60404_5613_1_670 ec60404_5613_1_441 Bool.true (nat_lit 1) (ec60404_5613_1_677 ec60404_5613_1_177 ec60404_5613_1_482 ec60404_5613_1_246 ec60404_5613_1_298 (ec60404_5613_1_674 ec60404_5613_1_127 ec60404_5613_1_147 (nat_lit 69) (ec60404_5613_1_665 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_5613_1_1138)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_5613_1_662 ec60404_5613_1_445 ec60404_5613_1_239 (nat_lit 100) (ec60404_5613_1_650 ec60404_5613_1_12 ec60404_5613_1_445 ec60404_5613_1_295 ec60404_5613_1_658)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec60404_5613_1_670 ec60404_5613_1_190 Bool.true (nat_lit 37) (ec60404_5613_1_677 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_5613_1_662) ec60404_5613_1_1312 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec60404_5613_1_1695 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_203 (ec60404_5613_1_663 d) (ec60404_5613_1_387 ec60404_5613_1_704) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) (nat_lit 0) ec60404_5613_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_727 d)) (ec60404_5613_1_746 d (nat_lit 1) (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1403 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_754 d ec60404_5613_1_366 ec60404_5613_1_704 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_727 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_53 d) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_749 d) (ec60404_5613_1_722 d ec60404_5613_1_63 (ec60404_5613_1_53 d) (ec60404_5613_1_573 d) (ec60404_5613_1_734 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec60404_5613_1_754 d ec60404_5613_1_345 ec60404_5613_1_582 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_727 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_308 (ec60404_5613_1_749 d) (ec60404_5613_1_722 d ec60404_5613_1_15 ec60404_5613_1_127 (ec60404_5613_1_458 d) (ec60404_5613_1_1235 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_727 d) (ec60404_5613_1_276 d) (ec60404_5613_1_401 d) ec60404_5613_1_503 ec60404_5613_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_727 d) (ec60404_5613_1_53 d) ec60404_5613_1_127 ec60404_5613_1_338 ec60404_5613_1_281 (ec60404_5613_1_746 d ec60404_5613_1_63 (ec60404_5613_1_53 d) (ec60404_5613_1_573 d) (ec60404_5613_1_734 d)) (ec60404_5613_1_746 d ec60404_5613_1_15 ec60404_5613_1_127 (ec60404_5613_1_458 d) (ec60404_5613_1_1235 d))) (ec60404_5613_1_722 d (nat_lit 1) (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1403 d)) (ec60404_5613_1_262 d))))

private theorem ec60404_5613_1_1696 :
    ∀ (d : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_423 d (ec60404_5613_1_1695 d)

private theorem ec60404_5613_1_1699 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_203 (ec60404_5613_1_695 i) ec60404_5613_1_841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) (nat_lit 0) ec60404_5613_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_783 i)) (ec60404_5613_1_780 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_802 i ec60404_5613_1_258 ec60404_5613_1_711 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_783 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_800 i) (ec60404_5613_1_782 i (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1416 i)) ec60404_5613_1_566) (ec60404_5613_1_802 i ec60404_5613_1_366 ec60404_5613_1_597 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_783 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_412 i) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_800 i) (ec60404_5613_1_782 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)) (ec60404_5613_1_451 i hi)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_783 i) (ec60404_5613_1_412 i) (ec60404_5613_1_361 i) ec60404_5613_1_338 ec60404_5613_1_442 (ec60404_5613_1_780 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_783 i) (ec60404_5613_1_54 i) ec60404_5613_1_187 ec60404_5613_1_308 ec60404_5613_1_204 (ec60404_5613_1_782 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)) (ec60404_5613_1_780 i (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1416 i))) (ec60404_5613_1_336 i))))

private theorem ec60404_5613_1_1700 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).2 (ec60404_5613_1_1699 i hi)

private theorem ec60404_5613_1_1704 :
    ∀ (i K d : Nat) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_155 (ec60404_5613_1_941 i K d B) ec60404_5613_1_560 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) (nat_lit 0) ec60404_5613_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_978 i K d B)) (ec60404_5613_1_981 i K d B ec60404_5613_1_34 (ec60404_5613_1_862 i K d B) ec60404_5613_1_269 (ec60404_5613_1_983 i K d B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_978 i K d B) ec60404_5613_1_322 ec60404_5613_1_416 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_978 i K d B) ec60404_5613_1_210 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_978 i K d B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_978 i K d B)) (ec60404_5613_1_984 i K d B (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1449 i K d B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_978 i K d B) ec60404_5613_1_175 (ec60404_5613_1_862 i K d B) ec60404_5613_1_214 ec60404_5613_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_978 i K d B) ec60404_5613_1_127 ec60404_5613_1_158 (nat_lit 1048576) (ec60404_5613_1_981 i K d B (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1449 i K d B))) (ec60404_5613_1_984 i K d B ec60404_5613_1_34 (ec60404_5613_1_862 i K d B) ec60404_5613_1_269 (ec60404_5613_1_983 i K d B)) (ec60404_5613_1_876 i K d B ec60404_5613_1_127 (ec60404_5613_1_872 i K d B ec60404_5613_1_179 (ec60404_5613_1_526 i) (ec60404_5613_1_1362 i K d B))).1))

private theorem ec60404_5613_1_1705 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) (ec60404_5613_1_1704 i K d B)

private theorem ec60404_5613_1_1721 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1699 i hi

private theorem ec60404_5613_1_1725 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1700 i hi

private theorem ec60404_5613_1_1727 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_452 K hk

private theorem ec60404_5613_1_1730 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_451 i hi

private theorem ec60404_5613_1_1736 :
    ∀ (z n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec60404_5613_1_41 z)

private theorem ec60404_5613_1_1770 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_5613_1_39 (ec60404_5613_1_73 (ec60404_5613_1_60 (ec60404_5613_1_989 i K d) (ec60404_5613_1_1018 i K d)) (ec60404_5613_1_60 (ec60404_5613_1_904 i K d B) (ec60404_5613_1_932 i K d B))) z :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ genericMarker.1.2.1.1.1.1.1

private theorem ec60404_5613_1_1771 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_477 d B) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1493 i K d B

private theorem ec60404_5613_1_1772 :
    ∀ (i K d : Nat) (B : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_878 i K d B

private theorem ec60404_5613_1_1774 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1116 i K d B

private theorem ec60404_5613_1_1776 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_54 i)) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1606 i K d B

private theorem ec60404_5613_1_1777 :
    ∀ (i K d : Nat) (B x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_862 i K d B) → @LE.le Real Real.instLE x (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_872 i K d B

private theorem ec60404_5613_1_1781 :
    ∀ (i K d : Nat) (B x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_5613_1_862 i K d B) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_5613_1_862 i K d B)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_5613_1_862 i K d B)) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_876 i K d B

private theorem ec60404_5613_1_1783 :
    ∀ (i K d : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1119 i K d B) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1122 i K d B

private theorem ec60404_5613_1_1784 :
    ∀ (i K d : Nat) (B : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) n x → @LT.lt Real Real.instLT (ec60404_5613_1_862 i K d B) x :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_877 i K d B

private theorem ec60404_5613_1_1785 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1705 i K d B

private theorem ec60404_5613_1_1787 :
    ∀ (i K d : Nat) (B c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) → @LT.lt Real Real.instLT (ec60404_5613_1_862 i K d B) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_874 i K d B

private theorem ec60404_5613_1_1788 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_85 ec60404_5613_1_583 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1538 i K d B

private theorem ec60404_5613_1_1789 :
    ∀ (i K d : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1118 i K d B

private theorem ec60404_5613_1_1790 :
    ∀ (i K d : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1119 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1123 i K d B

private theorem ec60404_5613_1_1791 :
    ∀ (i K d : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1111 i K d B

private theorem ec60404_5613_1_1793 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_31 ec60404_5613_1_292 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1609 i K d B

private theorem ec60404_5613_1_1798 :
    ∀ (z : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1763 z)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (@LE.le Real Real.instLE (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec60404_5613_1_1763 z)

private theorem ec60404_5613_1_1803 :
    ∀ (z : Nat), @Eq Real (ec60404_5613_1_1773 z) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_1773 z)

private theorem ec60404_5613_1_1804 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1752 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1752 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1752 z)

private theorem ec60404_5613_1_1808 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (@LE.le Real Real.instLE (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1798 z).2

private theorem ec60404_5613_1_1809 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec60404_5613_1_41 z) ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 27))).1

private theorem ec60404_5613_1_1810 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1763 z))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1798 z).1

private theorem ec60404_5613_1_1811 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1808 z).1

private theorem ec60404_5613_1_1812 :
    ∀ (d z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))))))))))))) :=
  fun (d z : Nat) ↦ ec60404_5613_1_414 d (ec60404_5613_1_1773 z)

private theorem ec60404_5613_1_1815 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1752 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1752 z)).2.1

private theorem ec60404_5613_1_1818 :
    ∀ (d z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) :=
  fun (d z : Nat) ↦ (ec60404_5613_1_1812 d z).1

private theorem ec60404_5613_1_1821 :
    ∀ (z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1816 z) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_1816 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_1816 z)

private theorem ec60404_5613_1_1822 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_1802 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_1802 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_5613_1_127)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_5613_1_1802 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_5613_1_127) :=
  fun (z : Nat) ↦ ec60404_5613_1_110 (ec60404_5613_1_1802 z) ec60404_5613_1_127

private theorem ec60404_5613_1_1824 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_5613_1_1802 z) ec60404_5613_1_180 → False) → @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_5613_1_1802 z) ec60404_5613_1_180

private theorem ec60404_5613_1_1825 :
    ∀ (d z : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) b → @Eq Real x y → @Eq Real a b :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_1817 d z)

private theorem ec60404_5613_1_1827 :
    ∀ (z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_5613_1_1816 z)) (ec60404_5613_1_1816 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_1816 z)

private theorem ec60404_5613_1_1828 :
    ∀ (d z : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_1817 d z) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) c :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_1817 d z)

private theorem ec60404_5613_1_1831 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1736 z ec60404_5613_1_75 (@Eq.refl Bool Bool.true)).2

private theorem ec60404_5613_1_1832 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1736 z ec60404_5613_1_89 (@Eq.refl Bool Bool.true)).2

private theorem ec60404_5613_1_1836 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1832 z).1

private theorem ec60404_5613_1_1837 :
    ∀ (d z : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1817 d z)

private theorem ec60404_5613_1_1838 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1831 z).2.1

private theorem ec60404_5613_1_1839 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1832 z).2.1

private theorem ec60404_5613_1_1842 :
    ∀ (d z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1835 d z) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_1835 d z) :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_1835 d z)

private theorem ec60404_5613_1_1846 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_189 d) :=
  fun (z : Nat) ↦ ec60404_5613_1_257 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1847 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) d t :=
  fun (z : Nat) ↦ ec60404_5613_1_274 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1848 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_189 (ec60404_5613_1_1844 z) :=
  fun (z : Nat) ↦ ec60404_5613_1_280 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1850 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189 d) :=
  fun (z : Nat) ↦ ec60404_5613_1_286 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1851 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1852 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @LE.le Real Real.instLE (ec60404_5613_1_1849 i K d B z) (ec60404_5613_1_1849 i K d B z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_5613_1_1849 i K d B z)

private theorem ec60404_5613_1_1853 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1854 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1855 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1856 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1857 :
    ∀ (d z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z))) :=
  fun (d z : Nat) ↦ (ec60404_5613_1_1812 d z).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_5613_1_1858 :
    ∀ (i K d : Nat) (B : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) n x → @LT.lt Real Real.instLT (ec60404_5613_1_1849 i K d B z) x :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_5613_1_1849 i K d B z)

private theorem ec60404_5613_1_1859 :
    ∀ (i K d : Nat) (B : Real) (z : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_5613_1_1849 i K d B z) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_5613_1_1849 i K d B z)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_5613_1_1849 i K d B z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_5613_1_1849 i K d B z) (nat_lit 1048576)

private theorem ec60404_5613_1_1860 :
    ∀ (i K d : Nat) (B : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1849 i K d B z) → @LT.lt Real Real.instLT (ec60404_5613_1_1849 i K d B z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1849 i K d B z)

private theorem ec60404_5613_1_1861 :
    ∀ (i K d : Nat) (B : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_5613_1_1849 i K d B z)

private theorem ec60404_5613_1_1862 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1763 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1763 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1763 z)).2.1 (ec60404_5613_1_1809 z)

private theorem ec60404_5613_1_1865 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1808 z).2.2.1 (ec60404_5613_1_1809 z)

private theorem ec60404_5613_1_1866 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_551 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_5613_1_551) Bool.true :=
  fun (z : Nat) ↦ ec60404_5613_1_1856 z ec60404_5613_1_551 Bool.true (nat_lit 9)

private theorem ec60404_5613_1_1867 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_576 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_386 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add ec60404_5613_1_576 ec60404_5613_1_386) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_5613_1_1853 z ec60404_5613_1_576 ec60404_5613_1_386 Bool.true Bool.true

private theorem ec60404_5613_1_1869 :
    ∀ (z : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_1802 z) ec60404_5613_1_180 → @LE.le Real Real.instLE (ec60404_5613_1_1823 z) ec60404_5613_1_559) → @LT.lt Real Real.instLT ec60404_5613_1_559 (ec60404_5613_1_1823 z) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_1802 z) ec60404_5613_1_180 → False :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_1802 z) ec60404_5613_1_180) (ec60404_5613_1_1823 z) ec60404_5613_1_559

private theorem ec60404_5613_1_1873 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1870 i K d B z) ec60404_5613_1_71 (ec60404_5613_1_1870 i K d B z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_161 (ec60404_5613_1_1870 i K d B z)

private theorem ec60404_5613_1_1874 :
    ∀ (i K d : Nat) (B : Real) (z d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1870 i K d B z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1870 i K d B z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_139 (ec60404_5613_1_1870 i K d B z)

private theorem ec60404_5613_1_1876 :
    ∀ (i K d : Nat) (B : Real) (z d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1870 i K d B z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1870 i K d B z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_162 (ec60404_5613_1_1870 i K d B z)

private theorem ec60404_5613_1_1878 :
    ∀ (d z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) ec60404_5613_1_127) (ec60404_5613_1_1816 z)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1816 z)) :=
  fun (d z : Nat) ↦ ec60404_5613_1_496 d (ec60404_5613_1_1816 z) (ec60404_5613_1_1816 z) (ec60404_5613_1_1827 z)

private theorem ec60404_5613_1_1879 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ec60404_5613_1_884 i K d B (ec60404_5613_1_41 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ @id (ec60404_5613_1_884 i K d B (ec60404_5613_1_41 z)) (@ec60404_5613_1_69 (ec60404_5613_1_904 i K d B) (ec60404_5613_1_932 i K d B) z (ec60404_5613_1_1770 i K d B z genericMarker).2)

private theorem ec60404_5613_1_1881 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_152 ec60404_5613_1_718 :=
  fun (z : Nat) ↦ ec60404_5613_1_1847 z ec60404_5613_1_152 (ec60404_5613_1_1823 z) ec60404_5613_1_718 (ec60404_5613_1_1848 z)

private theorem ec60404_5613_1_1882 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1772 i K d B (nat_lit 2) (ec60404_5613_1_41 z) (ec60404_5613_1_1879 i K d B z genericMarker)

private theorem ec60404_5613_1_1886 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1772 i K d B (nat_lit 1) (ec60404_5613_1_1752 z) (ec60404_5613_1_1882 i K d B z genericMarker)

private theorem ec60404_5613_1_1887 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_41 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1787 i K d B (ec60404_5613_1_41 z) (ec60404_5613_1_1785 i K d B) (ec60404_5613_1_1784 i K d B (nat_lit 3) (ec60404_5613_1_41 z) (ec60404_5613_1_1879 i K d B z genericMarker))

private theorem ec60404_5613_1_1888 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_88 ec60404_5613_1_493 :=
  fun (z : Nat) ↦ ec60404_5613_1_1847 z ec60404_5613_1_88 ec60404_5613_1_445 ec60404_5613_1_493 (ec60404_5613_1_1881 z)

private theorem ec60404_5613_1_1890 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_1763 z)) (ec60404_5613_1_1849 i K d B z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ (ec60404_5613_1_1859 i K d B z (ec60404_5613_1_1763 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_5613_1_1849 i K d B z) (ec60404_5613_1_1792 i K d B) (ec60404_5613_1_1806 z) (ec60404_5613_1_1852 i K d B z))).1

private theorem ec60404_5613_1_1892 :
    ∀ (d z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (ec60404_5613_1_1835 d z) :=
  fun (d z : Nat) ↦ ec60404_5613_1_408 d (ec60404_5613_1_1773 z) (ec60404_5613_1_542 d) (ec60404_5613_1_1816 z) (ec60404_5613_1_1835 d z) (ec60404_5613_1_409 d) (ec60404_5613_1_1803 z) (ec60404_5613_1_1878 d z)

private theorem ec60404_5613_1_1893 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1870 i K d B z) ec60404_5613_1_34 (ec60404_5613_1_1864 i K d B z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_138 (ec60404_5613_1_1870 i K d B z) ec60404_5613_1_34 (ec60404_5613_1_1778 i K d B) (ec60404_5613_1_1864 i K d B z) (ec60404_5613_1_1873 i K d B z)

private theorem ec60404_5613_1_1894 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_44 ec60404_5613_1_305 :=
  fun (z : Nat) ↦ ec60404_5613_1_1847 z ec60404_5613_1_44 ec60404_5613_1_170 ec60404_5613_1_305 (ec60404_5613_1_1888 z)

private theorem ec60404_5613_1_1895 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1811 z (ec60404_5613_1_1836 z (ec60404_5613_1_1887 i K d B z genericMarker))

private theorem ec60404_5613_1_1897 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (ec60404_5613_1_862 i K d B) (ec60404_5613_1_1823 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1784 i K d B (nat_lit 0) (ec60404_5613_1_1823 z) (ec60404_5613_1_1772 i K d B (nat_lit 0) (ec60404_5613_1_1802 z) (ec60404_5613_1_1886 i K d B z genericMarker))

private theorem ec60404_5613_1_1898 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1815 z (ec60404_5613_1_1804 z (ec60404_5613_1_1787 i K d B (ec60404_5613_1_1752 z) (ec60404_5613_1_1785 i K d B) (ec60404_5613_1_1784 i K d B (nat_lit 2) (ec60404_5613_1_1752 z) (ec60404_5613_1_1882 i K d B z genericMarker))))

private theorem ec60404_5613_1_1899 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1818 d z (ec60404_5613_1_1695 d) (ec60404_5613_1_1895 i K d B z genericMarker)

private theorem ec60404_5613_1_1900 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1802 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1787 i K d B (ec60404_5613_1_1802 z) (ec60404_5613_1_1785 i K d B) (ec60404_5613_1_1784 i K d B (nat_lit 1) (ec60404_5613_1_1802 z) (ec60404_5613_1_1886 i K d B z genericMarker))

private theorem ec60404_5613_1_1901 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_5613_1_1850 z (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_5613_1_1894 z)

private theorem ec60404_5613_1_1902 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1802 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1802 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1802 z)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1802 z) (ec60404_5613_1_1900 i K d B z genericMarker))

private theorem ec60404_5613_1_1903 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.mul (Nat.succ (nat_lit 20971071)) ec60404_5613_1_353) Bool.true :=
  fun (z : Nat) ↦ ec60404_5613_1_1856 z ec60404_5613_1_353 Bool.true (nat_lit 20971071) (ec60404_5613_1_1855 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_1845 z)) (ec60404_5613_1_1901 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_5613_1_1904 :
    ∀ (z : Nat), @LT.lt Real Real.instLT ec60404_5613_1_169 (ec60404_5613_1_1823 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add ec60404_5613_1_333 ec60404_5613_1_404) Bool.true :=
  fun (z : Nat) ↦ ec60404_5613_1_1855 z ec60404_5613_1_169 (ec60404_5613_1_1823 z) ec60404_5613_1_333 ec60404_5613_1_404 (ec60404_5613_1_1854 z ec60404_5613_1_127 ec60404_5613_1_302 (nat_lit 2097152) (ec60404_5613_1_1846 z (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_5613_1_1894 z))) (ec60404_5613_1_1850 z ec60404_5613_1_152 (ec60404_5613_1_1823 z) ec60404_5613_1_718 (ec60404_5613_1_1848 z))

private theorem ec60404_5613_1_1905 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) ec60404_5613_1_1055 Bool.true → @LT.lt Real Real.instLT ec60404_5613_1_559 (ec60404_5613_1_1823 z) :=
  fun (z : Nat) ↦ ec60404_5613_1_259 (ec60404_5613_1_1844 z) ec60404_5613_1_1055 ec60404_5613_1_559 (ec60404_5613_1_1823 z) ec60404_5613_1_555 ec60404_5613_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_1845 z) ec60404_5613_1_170 ec60404_5613_1_484 ec60404_5613_1_342 ec60404_5613_1_391 (ec60404_5613_1_1850 z ec60404_5613_1_44 ec60404_5613_1_170 ec60404_5613_1_305 (ec60404_5613_1_1888 z)) (ec60404_5613_1_1851 z ec60404_5613_1_445 ec60404_5613_1_372 (nat_lit 64) (ec60404_5613_1_1850 z ec60404_5613_1_88 ec60404_5613_1_445 ec60404_5613_1_493 (ec60404_5613_1_1881 z)))) (ec60404_5613_1_1846 z ec60404_5613_1_152 (ec60404_5613_1_1823 z) ec60404_5613_1_718 (ec60404_5613_1_1848 z)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec60404_5613_1_1906 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_710 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add ec60404_5613_1_743 ec60404_5613_1_710) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_5613_1_1853 z ec60404_5613_1_743 ec60404_5613_1_710 Bool.true Bool.true (ec60404_5613_1_1853 z ec60404_5613_1_411 ec60404_5613_1_577 Bool.false Bool.true (ec60404_5613_1_1856 z ec60404_5613_1_375 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_1845 z) ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_329 (nat_lit 0) (ec60404_5613_1_1846 z ec60404_5613_1_44 ec60404_5613_1_170 ec60404_5613_1_305 (ec60404_5613_1_1888 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_1845 z)) ec60404_5613_1_317)) (ec60404_5613_1_1856 z ec60404_5613_1_548 Bool.true (nat_lit 63) (ec60404_5613_1_1855 z ec60404_5613_1_473 ec60404_5613_1_178 ec60404_5613_1_397 ec60404_5613_1_335 (ec60404_5613_1_1854 z ec60404_5613_1_445 ec60404_5613_1_369 (nat_lit 10) (ec60404_5613_1_1846 z ec60404_5613_1_88 ec60404_5613_1_445 ec60404_5613_1_493 (ec60404_5613_1_1881 z))) (ec60404_5613_1_1851 z ec60404_5613_1_127 ec60404_5613_1_264 (nat_lit 7) (ec60404_5613_1_1901 z)) ec60404_5613_1_1668)))

private theorem ec60404_5613_1_1907 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1849 i K d B z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1849 i K d B z) (ec60404_5613_1_155 (ec60404_5613_1_1870 i K d B z) (Nat.add ec60404_5613_1_363 ec60404_5613_1_422) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1849 i K d B z) (nat_lit 0) ec60404_5613_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_1875 i K d B z)) (ec60404_5613_1_1876 i K d B z (nat_lit 1) (ec60404_5613_1_1849 i K d B z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1893 i K d B z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_1875 i K d B z) ec60404_5613_1_363 ec60404_5613_1_422 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_1875 i K d B z) ec60404_5613_1_265 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_1875 i K d B z) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1778 i K d B) (nat_lit 0) ec60404_5613_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_1875 i K d B z)) (ec60404_5613_1_1874 i K d B z ec60404_5613_1_34 (ec60404_5613_1_1778 i K d B) (ec60404_5613_1_1864 i K d B z) (ec60404_5613_1_1873 i K d B z)) (ec60404_5613_1_1704 i K d B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_1875 i K d B z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_1778 i K d B)) (ec60404_5613_1_1849 i K d B z) ec60404_5613_1_297 ec60404_5613_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_1875 i K d B z) (ec60404_5613_1_1778 i K d B) ec60404_5613_1_193 (nat_lit 1048576) (ec60404_5613_1_1876 i K d B z ec60404_5613_1_34 (ec60404_5613_1_1778 i K d B) (ec60404_5613_1_1864 i K d B z) (ec60404_5613_1_1873 i K d B z))) (ec60404_5613_1_1874 i K d B z (nat_lit 1) (ec60404_5613_1_1849 i K d B z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1893 i K d B z)) (ec60404_5613_1_1859 i K d B z (ec60404_5613_1_1778 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_5613_1_1849 i K d B z) (ec60404_5613_1_1792 i K d B) (ec60404_5613_1_1806 z) (ec60404_5613_1_1852 i K d B z))).1)))

private theorem ec60404_5613_1_1908 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1824 z (ec60404_5613_1_1869 z (ec60404_5613_1_1822 z (ec60404_5613_1_1900 i K d B z genericMarker)) (ec60404_5613_1_1905 z (ec60404_5613_1_1906 z (ec60404_5613_1_1867 z (ec60404_5613_1_1866 z (ec60404_5613_1_1904 z (ec60404_5613_1_237 (ec60404_5613_1_1778 i K d B) (ec60404_5613_1_1823 z) (ec60404_5613_1_195 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_755 ec60404_5613_1_169 (ec60404_5613_1_1778 i K d B) ec60404_5613_1_271 ec60404_5613_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_1775 i K d B) ec60404_5613_1_127 ec60404_5613_1_236 (nat_lit 2097152) (ec60404_5613_1_1791 i K d B (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_5613_1_1793 i K d B))) (ec60404_5613_1_1789 i K d B ec60404_5613_1_85 (ec60404_5613_1_1778 i K d B) ec60404_5613_1_583 (ec60404_5613_1_1774 i K d B)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_1775 i K d B) ec60404_5613_1_515 ec60404_5613_1_521 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_1775 i K d B) ec60404_5613_1_474 Bool.false (nat_lit 1048575) (ec60404_5613_1_1783 i K d B ec60404_5613_1_176 ec60404_5613_1_426 ec60404_5613_1_270 ec60404_5613_1_277 (ec60404_5613_1_1790 i K d B ec60404_5613_1_127 ec60404_5613_1_231 (nat_lit 2) (ec60404_5613_1_1789 i K d B (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_5613_1_1793 i K d B))) (ec60404_5613_1_1791 i K d B ec60404_5613_1_31 ec60404_5613_1_426 ec60404_5613_1_292 (ec60404_5613_1_1788 i K d B)) ec60404_5613_1_809)) (ec60404_5613_1_1783 i K d B ec60404_5613_1_434 (ec60404_5613_1_1778 i K d B) ec60404_5613_1_356 ec60404_5613_1_347 (ec60404_5613_1_1790 i K d B ec60404_5613_1_426 ec60404_5613_1_304 (nat_lit 1048576) (ec60404_5613_1_1789 i K d B ec60404_5613_1_31 ec60404_5613_1_426 ec60404_5613_1_292 (ec60404_5613_1_1788 i K d B))) (ec60404_5613_1_1791 i K d B ec60404_5613_1_85 (ec60404_5613_1_1778 i K d B) ec60404_5613_1_583 (ec60404_5613_1_1774 i K d B)) (ec60404_5613_1_1781 i K d B ec60404_5613_1_426 (ec60404_5613_1_1777 i K d B ec60404_5613_1_446 (ec60404_5613_1_108 i) (ec60404_5613_1_1504 i K d B))).1))) (ec60404_5613_1_1897 i K d B z genericMarker)))) (ec60404_5613_1_1903 z)))))

private theorem ec60404_5613_1_1913 :
    ∀ (d z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z))) :=
  fun (d z : Nat) ↦ ec60404_5613_1_1857 d z

private theorem ec60404_5613_1_1914 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1721 i hi

private theorem ec60404_5613_1_1916 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1730 i hi

private theorem ec60404_5613_1_1917 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1725 i hi

private theorem ec60404_5613_1_1918 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_1727 K hk

private theorem ec60404_5613_1_1929 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_186)) :=
  fun (m : Nat) ↦ (ec60404_5613_1_252 m).2.2.1

private theorem ec60404_5613_1_1945 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_5613_1_394 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_5613_1_394 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_5613_1_394 m)

private theorem ec60404_5613_1_1947 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 m) :=
  fun (m : Nat) ↦ (ec60404_5613_1_252 m).2.1 ec60404_5613_1_1669

private theorem ec60404_5613_1_1949 :
    ∀ (m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_41 m)

private theorem ec60404_5613_1_1961 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_5613_1_39 (ec60404_5613_1_1363 i K d (ec60404_5613_1_60 (ec60404_5613_1_1868 i K d B z) (ec60404_5613_1_1872 i K d B z))) m :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ genericMarker.1.2.1.1.1.1.1

private theorem ec60404_5613_1_1966 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_248))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_248))))))))))))) :=
  fun (m : Nat) ↦ ec60404_5613_1_1949 m ec60404_5613_1_248

private theorem ec60404_5613_1_1967 :
    ∀ (i K d : Nat) (B x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_862 i K d B) → @LE.le Real Real.instLE x (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1777 i K d B

private theorem ec60404_5613_1_1968 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_477 d B) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1771 i K d B

private theorem ec60404_5613_1_1969 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_54 i)) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1776 i K d B

private theorem ec60404_5613_1_1970 :
    ∀ (i K d : Nat) (B x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_5613_1_862 i K d B) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_5613_1_862 i K d B)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_5613_1_862 i K d B)) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1781 i K d B

private theorem ec60404_5613_1_1973 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_5613_1_1942 m)) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_5613_1_1942 m)).1

private theorem ec60404_5613_1_1974 :
    ∀ (m : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) c) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1976 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_1763 z)) (ec60404_5613_1_1849 i K d B z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_1890 i K d B z

private theorem ec60404_5613_1_1977 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_1971 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1978 :
    ∀ (m : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) c) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1984 :
    ∀ (m : Nat), @Eq Real (ec60404_5613_1_1971 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1987 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_431 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT (ec60404_5613_1_431 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_431 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_431 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_431 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (ec60404_5613_1_431 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_431 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_431 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_431 m) → @LE.le Real Real.instLE (ec60404_5613_1_431 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_431 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_431 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_5613_1_1949 m (ec60404_5613_1_431 m)

private theorem ec60404_5613_1_1988 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1849 i K d B z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_1907 i K d B z

private theorem ec60404_5613_1_1989 :
    ∀ (i K d : Nat) (B : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_1861 i K d B z

private theorem ec60404_5613_1_1992 :
    ∀ (i K d : Nat) (B : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1849 i K d B z) → @LT.lt Real Real.instLT (ec60404_5613_1_1849 i K d B z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_1860 i K d B z

private theorem ec60404_5613_1_1993 :
    ∀ (i K d : Nat) (B : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) n x → @LT.lt Real Real.instLT (ec60404_5613_1_1849 i K d B z) x :=
  fun (i K d : Nat) (B : Real) (z : Nat) ↦ ec60404_5613_1_1858 i K d B z

private theorem ec60404_5613_1_1996 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1802 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1802 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1902 i K d B z genericMarker

private theorem ec60404_5613_1_1997 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_248))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_248))))))))) :=
  fun (m : Nat) ↦ (ec60404_5613_1_1966 m).2.2.2.2

private theorem ec60404_5613_1_2002 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1899 i K d B z genericMarker

private theorem ec60404_5613_1_2005 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1895 i K d B z genericMarker

private theorem ec60404_5613_1_2006 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_41 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1887 i K d B z genericMarker

private theorem ec60404_5613_1_2007 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (ec60404_5613_1_862 i K d B) (ec60404_5613_1_1823 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1897 i K d B z genericMarker

private theorem ec60404_5613_1_2009 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1908 i K d B z genericMarker

private theorem ec60404_5613_1_2010 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1898 i K d B z genericMarker

private theorem ec60404_5613_1_2011 :
    ∀ (m : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) c) :=
  fun (m : Nat) ↦ ec60404_5613_1_1974 m ec60404_5613_1_127

private theorem ec60404_5613_1_2012 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1923 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_1923 m)) :=
  fun (m : Nat) ↦ (ec60404_5613_1_1949 m (ec60404_5613_1_1923 m)).1

private theorem ec60404_5613_1_2037 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1971 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1971 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)

private theorem ec60404_5613_1_2041 :
    ∀ (d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_1837 d z (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2043 :
    ∀ (z m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_2018 z m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2018 z m) y) c :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2018 z m)

private theorem ec60404_5613_1_2044 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2041 d z m).1

private theorem ec60404_5613_1_2045 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) :=
  fun (z m : Nat) ↦ (ec60404_5613_1_2037 z m).1

private theorem ec60404_5613_1_2049 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LE.le Real Real.instLE (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1749 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1749 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2050 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2053 :
    ∀ (z m : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_2015 z m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_2015 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_5613_1_2015 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (z m : Nat) ↦ ec60404_5613_1_81 (nat_lit 2) (ec60404_5613_1_2015 z m)

private theorem ec60404_5613_1_2054 :
    ∀ (d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2019 z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2019 z m)))))))))))))) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_414 d (ec60404_5613_1_2019 z m)

private theorem ec60404_5613_1_2056 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2034 d z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_2034 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_2034 d z m)

private theorem ec60404_5613_1_2060 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_5613_1_2034 d z m)) (ec60404_5613_1_2034 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_2034 d z m)

private theorem ec60404_5613_1_2066 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2054 d z m).1

private theorem ec60404_5613_1_2076 :
    ∀ (d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2059 d z m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2059 d z m))) (ec60404_5613_1_2059 d z m)) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_5613_1_2059 d z m)

private theorem ec60404_5613_1_2079 :
    ∀ (d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2059 d z m))) (ec60404_5613_1_2059 d z m) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2076 d z m).2

private theorem ec60404_5613_1_2080 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2059 d z m)) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2076 d z m).1

private theorem ec60404_5613_1_2086 :
    ∀ (z m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))) :=
  fun (z m : Nat) ↦ (ec60404_5613_1_2050 z m).2.2.2.2

private theorem ec60404_5613_1_2090 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1971 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1980 m) (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_2100 :
    ∀ (d z m : Nat), @Eq Real (ec60404_5613_1_2096 d z m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2096 d z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2103 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_412 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LT.lt Real Real.instLT (ec60404_5613_1_412 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_412 i) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_412 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_412 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_412 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_412 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_412 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_412 i) → @LE.le Real Real.instLE (ec60404_5613_1_412 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2059 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_412 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2059 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_412 i)))))))))))))) :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_2059 d z m) (ec60404_5613_1_412 i)

private theorem ec60404_5613_1_2104 :
    ∀ (d z m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_2096 d z m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2096 d z m) y) c :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2105 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast i) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (i d z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_5613_1_2071 d z m) i).2

private theorem ec60404_5613_1_2106 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m))) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2041 d z m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_5613_1_2112 :
    ∀ (i d z m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_2093 i d z m)

private theorem ec60404_5613_1_2117 :
    ∀ (i d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m))) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2105 i d z m).2.1

private theorem ec60404_5613_1_2118 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (ec60404_5613_1_1971 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_1945 m)

private theorem ec60404_5613_1_2125 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2114 d z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_2114 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_2114 d z m)

private theorem ec60404_5613_1_2126 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_5613_1_2114 d z m)) (ec60404_5613_1_2114 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_2114 d z m)

private theorem ec60404_5613_1_2144 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1923 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_431 m) (ec60404_5613_1_1923 m) (ec60404_5613_1_1947 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_1923 m) (ec60404_5613_1_431 m) (ec60404_5613_1_120 m))

private theorem ec60404_5613_1_2151 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1943 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1943 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1943 m)).2.1 ((ec60404_5613_1_1997 m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_445 ec60404_5613_1_1677))

private theorem ec60404_5613_1_2166 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2096 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2167 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)))))))))))))) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2112 i d z m (ec60404_5613_1_2071 d z m)

private theorem ec60404_5613_1_2169 :
    ∀ (i d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2105 i d z m).1 (ec60404_5613_1_2080 d z m)

private theorem ec60404_5613_1_2172 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → ec60404_5613_1_1863 i K d B z (ec60404_5613_1_41 m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ @id (ec60404_5613_1_1863 i K d B z (ec60404_5613_1_41 m)) (@ec60404_5613_1_69 (ec60404_5613_1_1868 i K d B z) (ec60404_5613_1_1872 i K d B z) m (ec60404_5613_1_1961 i K d B z m genericMarker).2)

private theorem ec60404_5613_1_2179 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2164 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2164 i d z m) → @LT.lt Real Real.instLT (Real.exp B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2164 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp B) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2164 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (Real.exp B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2164 i d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2164 i d z m) → @LE.le Real Real.instLE (Real.exp B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2164 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2164 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (Real.exp B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2164 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2164 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp B) → @LE.le Real Real.instLE (Real.exp B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2164 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2164 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp B)))))))))))))) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_2164 i d z m) (Real.exp B)

private theorem ec60404_5613_1_2183 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2173 i d B z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT (ec60404_5613_1_2173 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2173 i d B z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2173 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2173 i d B z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (ec60404_5613_1_2173 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2173 i d B z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2173 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2173 i d B z m) → @LE.le Real Real.instLE (ec60404_5613_1_2173 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2173 i d B z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2173 i d B z m)))))))))))))) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_111 i (ec60404_5613_1_2173 i d B z m)

private theorem ec60404_5613_1_2187 :
    ∀ (i d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m))) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2167 i d z m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_5613_1_2191 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec60404_5613_1_127 (ec60404_5613_1_2185 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_127 (ec60404_5613_1_2185 i d B z m)) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec60404_5613_1_127 (ec60404_5613_1_2185 i d B z m)

private theorem ec60404_5613_1_2218 :
    ∀ (d z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2079 d z m)

private theorem ec60404_5613_1_2224 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LT.lt Real Real.instLT (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2203 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_417 K)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2203 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_417 K)))))))))))))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)

private theorem ec60404_5613_1_2226 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_1989 i K d B z (nat_lit 2) (ec60404_5613_1_41 m) (ec60404_5613_1_2172 i K d B z m genericMarker)

private theorem ec60404_5613_1_2243 :
    ∀ (z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (ec60404_5613_1_2016 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_1977 m (ec60404_5613_1_1773 z) (ec60404_5613_1_1999 m) (ec60404_5613_1_1816 z) (ec60404_5613_1_2016 z m) (ec60404_5613_1_1984 m) (ec60404_5613_1_1803 z) (ec60404_5613_1_2011 m (ec60404_5613_1_1816 z) (ec60404_5613_1_1816 z) (ec60404_5613_1_1827 z))

private theorem ec60404_5613_1_2245 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1972 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_5613_1_1980 m) (ec60404_5613_1_1972 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_41 m) (ec60404_5613_1_1923 m) (ec60404_5613_1_431 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_1972 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_1980 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_1972 m)) (ec60404_5613_1_120 m))

private theorem ec60404_5613_1_2246 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_1849 i K d B z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1946 m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_1989 i K d B z (nat_lit 1) (ec60404_5613_1_1946 m) (ec60404_5613_1_2226 i K d B z m genericMarker)

private theorem ec60404_5613_1_2250 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_41 m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_1992 i K d B z (ec60404_5613_1_41 m) (ec60404_5613_1_1988 i K d B z) (ec60404_5613_1_1993 i K d B z (nat_lit 3) (ec60404_5613_1_41 m) (ec60404_5613_1_2172 i K d B z m genericMarker))

private theorem ec60404_5613_1_2276 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2022 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2022 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_2022 z m)).2.1 ((ec60404_5613_1_2086 z m).1 (ec60404_5613_1_1865 z) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_1973 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_1945 m))))

private theorem ec60404_5613_1_2288 :
    ∀ (i d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2167 i d z m).1 (ec60404_5613_1_2169 i d z m) (ec60404_5613_1_2080 d z m)

private theorem ec60404_5613_1_2291 :
    ∀ (i d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d_1) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_2285 i d B z m)

private theorem ec60404_5613_1_2292 :
    ∀ (i d : Nat) (B : Real) (z m k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_5613_1_150 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) k Bool.true → @LT.lt Real Real.instLT x y :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_203 (ec60404_5613_1_2285 i d B z m)

private theorem ec60404_5613_1_2293 :
    ∀ (i d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) d_1 t :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_2285 i d B z m)

private theorem ec60404_5613_1_2296 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_2285 i d B z m)

private theorem ec60404_5613_1_2299 :
    ∀ (i d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d_1) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_2285 i d B z m)

private theorem ec60404_5613_1_2305 :
    ∀ (i d : Nat) (B : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) (Nat.add k l) (Bool.or s t) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2295 i d B z m)

private theorem ec60404_5613_1_2307 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2295 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_2295 i d B z m)

private theorem ec60404_5613_1_2310 :
    ∀ (i d : Nat) (B : Real) (z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2295 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2295 i d B z m) y l → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) (Nat.add k l) Bool.true :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_2295 i d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec60404_5613_1_2319 :
    ∀ (i d : Nat) (B : Real) (z m : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) ec60404_5613_1_366 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) ec60404_5613_1_596 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) (Nat.add ec60404_5613_1_366 ec60404_5613_1_596) (Bool.or s t) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2305 i d B z m ec60404_5613_1_366 ec60404_5613_1_596

private theorem ec60404_5613_1_2322 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_248)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (ec60404_5613_1_1997 m).2.2.2.2.2.2.1 ((ec60404_5613_1_1966 m).1 (ec60404_5613_1_2250 i K d B z m genericMarker) ec60404_5613_1_1677)

private theorem ec60404_5613_1_2334 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_431 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_431 m))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (ec60404_5613_1_1987 m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_5613_1_1987 m).1 (ec60404_5613_1_2250 i K d B z m genericMarker) (ec60404_5613_1_1947 m))

private theorem ec60404_5613_1_2339 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (ec60404_5613_1_1849 i K d B z) (ec60404_5613_1_2017 m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_1993 i K d B z (nat_lit 0) (ec60404_5613_1_2017 m) (ec60404_5613_1_1989 i K d B z (nat_lit 0) (ec60404_5613_1_1975 m) (ec60404_5613_1_2246 i K d B z m genericMarker))

private theorem ec60404_5613_1_2340 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1946 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1946 m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1946 m) (ec60404_5613_1_1992 i K d B z (ec60404_5613_1_1946 m) (ec60404_5613_1_1988 i K d B z) (ec60404_5613_1_1993 i K d B z (nat_lit 2) (ec60404_5613_1_1946 m) (ec60404_5613_1_2226 i K d B z m genericMarker))))

private theorem ec60404_5613_1_2341 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_1923 m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2012 m (ec60404_5613_1_2250 i K d B z m genericMarker) (ec60404_5613_1_2144 m)

private theorem ec60404_5613_1_2352 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2018 z m)) (ec60404_5613_1_2034 d z m) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_408 d (ec60404_5613_1_2018 z m) (ec60404_5613_1_542 d) (ec60404_5613_1_2016 z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_409 d) (ec60404_5613_1_2243 z m) (ec60404_5613_1_1978 m (ec60404_5613_1_542 d) (ec60404_5613_1_1816 z) (ec60404_5613_1_1922 d z) (ec60404_5613_1_1878 d z))

private theorem ec60404_5613_1_2357 :
    ∀ (i d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m))) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2187 i d z m (ec60404_5613_1_2288 i d z m)

private theorem ec60404_5613_1_2358 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1975 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1975 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1975 m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1975 m) (ec60404_5613_1_1992 i K d B z (ec60404_5613_1_1975 m) (ec60404_5613_1_1988 i K d B z) (ec60404_5613_1_1993 i K d B z (nat_lit 1) (ec60404_5613_1_1975 m) (ec60404_5613_1_2246 i K d B z m genericMarker))))

private theorem ec60404_5613_1_2359 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B)) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ (ec60404_5613_1_2179 i d B z m).1 (ec60404_5613_1_2288 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).1

private theorem ec60404_5613_1_2360 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (ec60404_5613_1_2049 z m).1 ((ec60404_5613_1_1831 z).1 (ec60404_5613_1_2006 i K d B z genericMarker)) (ec60404_5613_1_2341 i K d B z m genericMarker_1)

private theorem ec60404_5613_1_2371 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m))) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (ec60404_5613_1_2086 z m).2.2.2.2.2.2.1 ((ec60404_5613_1_2050 z m).1 (ec60404_5613_1_2005 i K d B z genericMarker) (ec60404_5613_1_2341 i K d B z m genericMarker_1))

private theorem ec60404_5613_1_2373 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1749 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m))) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (ec60404_5613_1_2049 z m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_5613_1_2360 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2375 :
    ∀ (i d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2096 d z m)) (ec60404_5613_1_2133 i d z m) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_58 i (ec60404_5613_1_2096 d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2133 i d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_2100 d z m) (ec60404_5613_1_306 i (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2126 d z m))

private theorem ec60404_5613_1_2383 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2045 z m (ec60404_5613_1_2090 m (ec60404_5613_1_2341 i K d B z m genericMarker_1) (ec60404_5613_1_2118 m)) (ec60404_5613_1_2005 i K d B z genericMarker)

private theorem ec60404_5613_1_2386 :
    ∀ (i d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m)) :=
  fun (i d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ (ec60404_5613_1_2183 i d B z m).1 (ec60404_5613_1_1914 i hi) (ec60404_5613_1_2359 i d B z m)

private theorem ec60404_5613_1_2388 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2164 i d z m) (Real.exp B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2164 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp B))) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ (ec60404_5613_1_2179 i d B z m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_5613_1_2359 i d B z m)

private theorem ec60404_5613_1_2390 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2066 d z m (ec60404_5613_1_1695 d) (ec60404_5613_1_2383 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2404 :
    ∀ (i d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (ec60404_5613_1_2069 i d z m) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_58 i (ec60404_5613_1_2059 d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2069 i d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_2352 d z m) (ec60404_5613_1_306 i (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2060 d z m))

private theorem ec60404_5613_1_2405 :
    ∀ (z m : Nat), @Eq Real (ec60404_5613_1_2018 z m) (ec60404_5613_1_2022 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_1773 z) (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_2018 z m) (ec60404_5613_1_2022 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_1795 z (ec60404_5613_1_1971 m)) (ec60404_5613_1_2018 z m) (ec60404_5613_1_2016 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_1773 z) (ec60404_5613_1_1971 m) (ec60404_5613_1_1816 z) (ec60404_5613_1_1999 m) (ec60404_5613_1_2016 z m) (ec60404_5613_1_1803 z) (ec60404_5613_1_1984 m) (ec60404_5613_1_1978 m (ec60404_5613_1_1816 z) ec60404_5613_1_127 (ec60404_5613_1_1816 z) (ec60404_5613_1_1821 z))) (ec60404_5613_1_2243 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2022 z m)) (ec60404_5613_1_1945 m)

private theorem ec60404_5613_1_2425 :
    ∀ (i d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2173 i d B z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2173 i d B z m))) :=
  fun (i d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ (ec60404_5613_1_2183 i d B z m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_5613_1_2386 i d hi B z m)

private theorem ec60404_5613_1_2436 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) ec60404_5613_1_63 (ec60404_5613_1_2199 i d B z m) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2293 i d B z m ec60404_5613_1_63 (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2199 i d B z m) (ec60404_5613_1_2296 i d B z m)

private theorem ec60404_5613_1_2438 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) (ec60404_5613_1_2185 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 ec60404_5613_1_63) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2291 i d B z m ec60404_5613_1_63 (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2199 i d B z m) (ec60404_5613_1_2296 i d B z m)

private theorem ec60404_5613_1_2440 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2096 d z m) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2166 d z m (ec60404_5613_1_2390 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_2218 d z m)

private theorem ec60404_5613_1_2463 :
    ∀ (d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2059 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2042 d z m)) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2042 d z m) (ec60404_5613_1_1825 d z (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2042 d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_1920 d z (ec60404_5613_1_1971 m)) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_1828 d z (ec60404_5613_1_1971 m) (ec60404_5613_1_1922 d z) (ec60404_5613_1_1999 m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_1892 d z) (ec60404_5613_1_1984 m) (ec60404_5613_1_1978 m (ec60404_5613_1_1922 d z) ec60404_5613_1_127 (ec60404_5613_1_1922 d z) (ec60404_5613_1_1842 d z))) (ec60404_5613_1_2352 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2042 d z m)) (ec60404_5613_1_1945 m))

private theorem ec60404_5613_1_2464 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_721 d_1) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)

private theorem ec60404_5613_1_2466 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_721 d_1) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)

private theorem ec60404_5613_1_2467 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)

private theorem ec60404_5613_1_2468 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) d_1 t :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)

private theorem ec60404_5613_1_2469 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add k l) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2470 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2471 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2472 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2473 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2474 :
    ∀ (i K d : Nat) (B : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2475 :
    ∀ (i K d : Nat) (B : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2476 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2477 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2478 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_2465 i K d B z m)

private theorem ec60404_5613_1_2479 :
    ∀ (i K d : Nat) (B : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_127 ec60404_5613_1_761 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_127) (Nat.mul n ec60404_5613_1_761) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2470 i K d B z m ec60404_5613_1_127 ec60404_5613_1_761

private theorem ec60404_5613_1_2481 :
    ∀ (i K d : Nat) (B : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_445 ec60404_5613_1_826 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_445) (Nat.mul n ec60404_5613_1_826) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2470 i K d B z m ec60404_5613_1_445 ec60404_5613_1_826

private theorem ec60404_5613_1_2483 :
    ∀ (i K d : Nat) (B : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1752 z)) ec60404_5613_1_907 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec60404_5613_1_1752 z))) (Nat.mul n ec60404_5613_1_907) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_1752 z) ec60404_5613_1_907

private theorem ec60404_5613_1_2490 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) ec60404_5613_1_15 ec60404_5613_1_309 :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2293 i d B z m ec60404_5613_1_15 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_309 (ec60404_5613_1_2436 i d B z m)

private theorem ec60404_5613_1_2491 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2186 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 ec60404_5613_1_15) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2299 i d B z m ec60404_5613_1_15 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_309 (ec60404_5613_1_2436 i d B z m)

private theorem ec60404_5613_1_2507 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 (nat_lit 1)) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2291 i d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_2490 i d B z m)

private theorem ec60404_5613_1_2519 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)

private theorem ec60404_5613_1_2520 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 d_1) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)

private theorem ec60404_5613_1_2521 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 d_1) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)

private theorem ec60404_5613_1_2523 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) d_1 t :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)

private theorem ec60404_5613_1_2524 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2525 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2526 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2527 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2528 :
    ∀ (i K d : Nat) (B : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2529 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2530 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add k l) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2531 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2532 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2533 :
    ∀ (i K d : Nat) (B : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2534 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_2522 i K d B z m)

private theorem ec60404_5613_1_2535 :
    ∀ (i K d : Nat) (B : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_127 ec60404_5613_1_917 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_127) (Nat.mul n ec60404_5613_1_917) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2534 i K d B z m ec60404_5613_1_127 ec60404_5613_1_917

private theorem ec60404_5613_1_2536 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1946 m)) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) y)) (Nat.add k l) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2532 i K d B z m (ec60404_5613_1_1946 m)

private theorem ec60404_5613_1_2557 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec60404_5613_1_2096 d z m) ec60404_5613_1_127 (ec60404_5613_1_54 i) (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2104 d z m ec60404_5613_1_127 (ec60404_5613_1_2114 d z m) ec60404_5613_1_127 (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2100 d z m) ec60404_5613_1_131 (ec60404_5613_1_2125 d z m)) (ec60404_5613_1_2100 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2101 d z m (ec60404_5613_1_54 i)) (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2133 i d z m) (ec60404_5613_1_2104 d z m (ec60404_5613_1_54 i) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2133 i d z m) (ec60404_5613_1_2100 d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_72 i (ec60404_5613_1_2114 d z m) ec60404_5613_1_127 (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2125 d z m))) (ec60404_5613_1_2375 i d z m)) (ec60404_5613_1_2440 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_1917 i hi)

private theorem ec60404_5613_1_2581 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_715 (ec60404_5613_1_2458 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_715 (ec60404_5613_1_2028 m) (ec60404_5613_1_2458 i K d B z m) (ec60404_5613_1_2467 i K d B z m)

private theorem ec60404_5613_1_2582 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LE.le Real Real.instLE (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) :=
  fun (i K d : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec60404_5613_1_2018 z m) ec60404_5613_1_176 (ec60404_5613_1_401 d) (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec60404_5613_1_2018 z m) (nat_lit 2) ec60404_5613_1_127 (ec60404_5613_1_2018 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2033 z m ec60404_5613_1_127) (ec60404_5613_1_2018 z m) (ec60404_5613_1_2016 z m) (ec60404_5613_1_2043 z m ec60404_5613_1_127 (ec60404_5613_1_2016 z m) ec60404_5613_1_127 (ec60404_5613_1_2016 z m) (ec60404_5613_1_2243 z m) ec60404_5613_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_2016 z m))) (ec60404_5613_1_2243 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2033 z m (ec60404_5613_1_401 d)) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2043 z m (ec60404_5613_1_401 d) (ec60404_5613_1_2016 z m) (ec60404_5613_1_542 d) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2243 z m) (ec60404_5613_1_409 d) (ec60404_5613_1_1974 m (ec60404_5613_1_1816 z) (ec60404_5613_1_542 d) (ec60404_5613_1_1922 d z) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_401 d) (ec60404_5613_1_1816 z) ec60404_5613_1_127 (ec60404_5613_1_1816 z) (ec60404_5613_1_1821 z)))) (ec60404_5613_1_2352 d z m)) (ec60404_5613_1_2383 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_200 (ec60404_5613_1_647 d) (Nat.add ec60404_5613_1_500 ec60404_5613_1_594) ec60404_5613_1_176 (ec60404_5613_1_401 d) (Nat.mul (nat_lit 2) ec60404_5613_1_268) ec60404_5613_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_733 d) ec60404_5613_1_127 ec60404_5613_1_268 (nat_lit 2) (ec60404_5613_1_745 d ec60404_5613_1_22 ec60404_5613_1_127 (ec60404_5613_1_461 d) (ec60404_5613_1_1236 d))) (ec60404_5613_1_730 d (nat_lit 1) (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_5613_1_1402 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_733 d) ec60404_5613_1_500 ec60404_5613_1_594 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_733 d) ec60404_5613_1_127 (ec60404_5613_1_53 d) ec60404_5613_1_316 ec60404_5613_1_352 (ec60404_5613_1_1405 d) (ec60404_5613_1_745 d ec60404_5613_1_94 (ec60404_5613_1_53 d) (ec60404_5613_1_570 d) (ec60404_5613_1_741 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) (ec60404_5613_1_360 ec60404_5613_1_578) ec60404_5613_1_127 (ec60404_5613_1_53 d) ec60404_5613_1_196 ec60404_5613_1_338 (ec60404_5613_1_655 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1339 d)) (ec60404_5613_1_666 d ec60404_5613_1_63 (ec60404_5613_1_53 d) ec60404_5613_1_489 (ec60404_5613_1_654 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_661 d) ec60404_5613_1_345 ec60404_5613_1_578 Bool.false Bool.false (ec60404_5613_1_673 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_661 d)) (ec60404_5613_1_655 d ec60404_5613_1_15 ec60404_5613_1_171 ec60404_5613_1_309 (ec60404_5613_1_1130 d)) ec60404_5613_1_566) (ec60404_5613_1_673 d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_171 ec60404_5613_1_127) (ec60404_5613_1_53 d) ec60404_5613_1_437 ec60404_5613_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_661 d) ec60404_5613_1_171 ec60404_5613_1_127 ec60404_5613_1_281 ec60404_5613_1_204 (ec60404_5613_1_666 d ec60404_5613_1_15 ec60404_5613_1_171 ec60404_5613_1_309 (ec60404_5613_1_1130 d)) (ec60404_5613_1_666 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1339 d))) (ec60404_5613_1_655 d ec60404_5613_1_63 (ec60404_5613_1_53 d) ec60404_5613_1_489 (ec60404_5613_1_654 d)) (ec60404_5613_1_112 d hd).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_733 d) (ec60404_5613_1_276 d) (ec60404_5613_1_401 d) ec60404_5613_1_508 ec60404_5613_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_733 d) (ec60404_5613_1_53 d) ec60404_5613_1_127 ec60404_5613_1_334 ec60404_5613_1_316 (ec60404_5613_1_730 d ec60404_5613_1_94 (ec60404_5613_1_53 d) (ec60404_5613_1_570 d) (ec60404_5613_1_741 d)) (ec60404_5613_1_1405 d)) (ec60404_5613_1_745 d (nat_lit 1) (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_5613_1_1402 d)) (ec60404_5613_1_262 d))))

private theorem ec60404_5613_1_2586 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) (Nat.add ec60404_5613_1_479 ec60404_5613_1_308) Bool.false :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2295 i d B z m) (ec60404_5613_1_2189 i d B z m) (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_479 ec60404_5613_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_2295 i d B z m) ec60404_5613_1_127 (ec60404_5613_1_2185 i d B z m) ec60404_5613_1_204 ec60404_5613_1_338 (ec60404_5613_1_2299 i d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_2490 i d B z m)) (ec60404_5613_1_2299 i d B z m ec60404_5613_1_63 (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2199 i d B z m) (ec60404_5613_1_2296 i d B z m))) (ec60404_5613_1_2291 i d B z m ec60404_5613_1_15 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_309 (ec60404_5613_1_2436 i d B z m)) (ec60404_5613_1_2191 i d B z m)

private theorem ec60404_5613_1_2587 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_702 (ec60404_5613_1_2457 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_702 (ec60404_5613_1_449 K) (ec60404_5613_1_2457 i K d B z m) (ec60404_5613_1_2581 i K d B z m)

private theorem ec60404_5613_1_2588 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_899 (ec60404_5613_1_2517 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_899 (ec60404_5613_1_2028 m) (ec60404_5613_1_2517 i K d B z m) (ec60404_5613_1_2519 i K d B z m)

private theorem ec60404_5613_1_2591 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_690 (ec60404_5613_1_2430 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_690 (ec60404_5613_1_2228 i K d B z m) (ec60404_5613_1_2430 i K d B z m) (ec60404_5613_1_2587 i K d B z m)

private theorem ec60404_5613_1_2596 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_669 (ec60404_5613_1_2414 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_669 (ec60404_5613_1_2113 i d z m) (ec60404_5613_1_2414 i K d B z m) (ec60404_5613_1_2591 i K d B z m)

private theorem ec60404_5613_1_2598 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_893 (ec60404_5613_1_2512 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_893 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2512 i K d B z m) (ec60404_5613_1_2588 i K d B z m)

private theorem ec60404_5613_1_2602 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_640 (ec60404_5613_1_2403 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_640 (ec60404_5613_1_450 i) (ec60404_5613_1_2403 i K d B z m) (ec60404_5613_1_2596 i K d B z m)

private theorem ec60404_5613_1_2603 :
    ∀ (i d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2203 i d B z m) :=
  fun (i d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_170 (ec60404_5613_1_2203 i d B z m) ec60404_5613_1_328 (ec60404_5613_1_121 ec60404_5613_1_127 (ec60404_5613_1_2186 i d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec60404_5613_1_2292 i d B z m ec60404_5613_1_709 ec60404_5613_1_127 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_196 ec60404_5613_1_281 (ec60404_5613_1_2507 i d B z m) (ec60404_5613_1_2491 i d B z m) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_2319 i d B z m Bool.true Bool.false (ec60404_5613_1_2310 i d B z m (ec60404_5613_1_2185 i d B z m) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_2307 i d B z m) (ec60404_5613_1_2438 i d B z m) (ec60404_5613_1_2386 i d hi B z m)) (ec60404_5613_1_2586 i d B z m))))

private theorem ec60404_5613_1_2607 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_630 (ec60404_5613_1_2379 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_630 (ec60404_5613_1_2215 i d B z m) (ec60404_5613_1_2379 i K d B z m) (ec60404_5613_1_2602 i K d B z m)

private theorem ec60404_5613_1_2608 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_882 (ec60404_5613_1_2506 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_882 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2506 i K d B z m) (ec60404_5613_1_2598 i K d B z m)

private theorem ec60404_5613_1_2613 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_620 (ec60404_5613_1_2369 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_620 (ec60404_5613_1_2055 z m) (ec60404_5613_1_2369 i K d B z m) (ec60404_5613_1_2607 i K d B z m)

private theorem ec60404_5613_1_2617 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_605 (ec60404_5613_1_2365 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_605 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2365 i K d B z m) (ec60404_5613_1_2613 i K d B z m)

private theorem ec60404_5613_1_2620 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_865 (ec60404_5613_1_2504 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_865 (ec60404_5613_1_125 i) (ec60404_5613_1_2504 i K d B z m) (ec60404_5613_1_2608 i K d B z m)

private theorem ec60404_5613_1_2622 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_587 (ec60404_5613_1_2349 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_587 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2349 i K d B z m) (ec60404_5613_1_2617 i K d B z m)

private theorem ec60404_5613_1_2625 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_564 (ec60404_5613_1_2347 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_564 (ec60404_5613_1_417 K) (ec60404_5613_1_2347 i K d B z m) (ec60404_5613_1_2622 i K d B z m)

private theorem ec60404_5613_1_2627 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_854 (ec60404_5613_1_2502 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_854 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2502 i K d B z m) (ec60404_5613_1_2620 i K d B z m)

private theorem ec60404_5613_1_2628 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_547 (ec60404_5613_1_2342 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_547 (ec60404_5613_1_412 i) (ec60404_5613_1_2342 i K d B z m) (ec60404_5613_1_2625 i K d B z m)

private theorem ec60404_5613_1_2632 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_536 (ec60404_5613_1_2336 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_536 (ec60404_5613_1_1796 z) (ec60404_5613_1_2336 i K d B z m) (ec60404_5613_1_2628 i K d B z m)

private theorem ec60404_5613_1_2633 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_520 (ec60404_5613_1_2323 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_520 (ec60404_5613_1_1823 z) (ec60404_5613_1_2323 i K d B z m) (ec60404_5613_1_2632 i K d B z m)

private theorem ec60404_5613_1_2634 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2096 d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_851) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_851 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2499 i K d B z m) (ec60404_5613_1_2627 i K d B z m)

private theorem ec60404_5613_1_2635 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_851 (ec60404_5613_1_2499 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_851 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2499 i K d B z m) (ec60404_5613_1_2627 i K d B z m)

private theorem ec60404_5613_1_2636 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_505 (ec60404_5613_1_2284 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_505 (ec60404_5613_1_1802 z) (ec60404_5613_1_2284 i K d B z m) (ec60404_5613_1_2633 i K d B z m)

private theorem ec60404_5613_1_2637 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (ec60404_5613_1_1802 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_721 ec60404_5613_1_505) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2464 i K d B z m ec60404_5613_1_505 (ec60404_5613_1_1802 z) (ec60404_5613_1_2284 i K d B z m) (ec60404_5613_1_2633 i K d B z m)

private theorem ec60404_5613_1_2638 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_475 (ec60404_5613_1_2270 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_475 (ec60404_5613_1_1752 z) (ec60404_5613_1_2270 i K d B z m) (ec60404_5613_1_2636 i K d B z m)

private theorem ec60404_5613_1_2639 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1752 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_721 ec60404_5613_1_475) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2466 i K d B z m ec60404_5613_1_475 (ec60404_5613_1_1752 z) (ec60404_5613_1_2270 i K d B z m) (ec60404_5613_1_2636 i K d B z m)

private theorem ec60404_5613_1_2640 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_833 (ec60404_5613_1_2496 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_833 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2496 i K d B z m) (ec60404_5613_1_2635 i K d B z m)

private theorem ec60404_5613_1_2641 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_440 (ec60404_5613_1_2265 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_440 (ec60404_5613_1_1813 z) (ec60404_5613_1_2265 i K d B z m) (ec60404_5613_1_2638 i K d B z m)

private theorem ec60404_5613_1_2643 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (ec60404_5613_1_1964 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_721 ec60404_5613_1_415) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2464 i K d B z m ec60404_5613_1_415 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2242 i K d z m) (ec60404_5613_1_2641 i K d B z m)

private theorem ec60404_5613_1_2644 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_415 (ec60404_5613_1_2242 i K d z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_415 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2242 i K d z m) (ec60404_5613_1_2641 i K d B z m)

private theorem ec60404_5613_1_2645 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_407 (ec60404_5613_1_2239 i d z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_407 (ec60404_5613_1_52 K) (ec60404_5613_1_2239 i d z m) (ec60404_5613_1_2644 i K d B z m)

private theorem ec60404_5613_1_2646 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_824 (ec60404_5613_1_2487 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_824 (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2487 i K d B z m) (ec60404_5613_1_2640 i K d B z m)

private theorem ec60404_5613_1_2647 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_377 (ec60404_5613_1_2214 i d z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_377 (ec60404_5613_1_1797 z) (ec60404_5613_1_2214 i d z m) (ec60404_5613_1_2645 i K d B z m)

private theorem ec60404_5613_1_2648 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_350 (ec60404_5613_1_2182 d z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_350 (ec60404_5613_1_54 i) (ec60404_5613_1_2182 d z m) (ec60404_5613_1_2647 i K d B z m)

private theorem ec60404_5613_1_2649 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2111 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_807) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_807 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2482 i K d B z m) (ec60404_5613_1_2646 i K d B z m)

private theorem ec60404_5613_1_2650 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_807 (ec60404_5613_1_2482 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_807 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2482 i K d B z m) (ec60404_5613_1_2646 i K d B z m)

private theorem ec60404_5613_1_2652 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_171) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_721 ec60404_5613_1_263) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2466 i K d B z m ec60404_5613_1_263 ec60404_5613_1_171 (ec60404_5613_1_2168 d z m) (ec60404_5613_1_2648 i K d B z m)

private theorem ec60404_5613_1_2653 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_263 (ec60404_5613_1_2168 d z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_263 ec60404_5613_1_171 (ec60404_5613_1_2168 d z m) (ec60404_5613_1_2648 i K d B z m)

private theorem ec60404_5613_1_2654 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_225 (ec60404_5613_1_2152 d z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_225 (ec60404_5613_1_421 d) (ec60404_5613_1_2152 d z m) (ec60404_5613_1_2653 i K d B z m)

private theorem ec60404_5613_1_2655 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_168 (ec60404_5613_1_2136 d z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_168 ec60404_5613_1_445 (ec60404_5613_1_2136 d z m) (ec60404_5613_1_2654 i K d B z m)

private theorem ec60404_5613_1_2656 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) ec60404_5613_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_721 ec60404_5613_1_168) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2464 i K d B z m ec60404_5613_1_168 ec60404_5613_1_445 (ec60404_5613_1_2136 d z m) (ec60404_5613_1_2654 i K d B z m)

private theorem ec60404_5613_1_2657 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_770 (ec60404_5613_1_2459 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_770 (ec60404_5613_1_2001 m) (ec60404_5613_1_2459 i K d B z m) (ec60404_5613_1_2650 i K d B z m)

private theorem ec60404_5613_1_2658 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_66 (ec60404_5613_1_574 d) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_66 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_574 d) (ec60404_5613_1_2655 i K d B z m)

private theorem ec60404_5613_1_2659 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) ec60404_5613_1_48 ec60404_5613_1_315 :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2468 i K d B z m ec60404_5613_1_48 (ec60404_5613_1_401 d) ec60404_5613_1_315 (ec60404_5613_1_2658 i K d B z m)

private theorem ec60404_5613_1_2660 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_763 (ec60404_5613_1_2456 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_763 (ec60404_5613_1_2091 i d z m) (ec60404_5613_1_2456 i K d B z m) (ec60404_5613_1_2657 i K d B z m)

private theorem ec60404_5613_1_2661 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_721 (nat_lit 1)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2464 i K d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10671255026640630214788821317000108858408960)) (ec60404_5613_1_2659 i K d B z m)

private theorem ec60404_5613_1_2663 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_5613_1_127) (Nat.mul (nat_lit 1048576) ec60404_5613_1_761) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2479 i K d B z m (nat_lit 1048576) (ec60404_5613_1_2661 i K d B z m)

private theorem ec60404_5613_1_2664 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_737 (ec60404_5613_1_2455 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_737 (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2455 i K d B z m) (ec60404_5613_1_2660 i K d B z m)

private theorem ec60404_5613_1_2665 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_713 (ec60404_5613_1_2433 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_713 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2433 i K d B z m) (ec60404_5613_1_2664 i K d B z m)

private theorem ec60404_5613_1_2666 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2108 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_713) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_713 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2433 i K d B z m) (ec60404_5613_1_2664 i K d B z m)

private theorem ec60404_5613_1_2667 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2108 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_713) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_713 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2433 i K d B z m) (ec60404_5613_1_2664 i K d B z m)

private theorem ec60404_5613_1_2674 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2059 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1225 ec60404_5613_1_1222) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) ec60404_5613_1_1225 ec60404_5613_1_1222 (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_854 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2502 i K d B z m) (ec60404_5613_1_2620 i K d B z m)) (ec60404_5613_1_2634 i K d B z m)

private theorem ec60404_5613_1_2675 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1225 ec60404_5613_1_1222) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2674 i K d B z m (ec60404_5613_1_2079 d z m)

private theorem ec60404_5613_1_2676 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2228 i K d B z m) ec60404_5613_1_467) (Nat.add ec60404_5613_1_1039 ec60404_5613_1_837) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_2228 i K d B z m) ec60404_5613_1_467 ec60404_5613_1_1039 ec60404_5613_1_837 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_690 (ec60404_5613_1_2228 i K d B z m) (ec60404_5613_1_2430 i K d B z m) (ec60404_5613_1_2587 i K d B z m)) (ec60404_5613_1_2481 i K d B z m (nat_lit 2) (ec60404_5613_1_2656 i K d B z m))

private theorem ec60404_5613_1_2677 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2083 d z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1170 (nat_lit 0)) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_2083 d z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_1170 (nat_lit 0) (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_737 (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2455 i K d B z m) (ec60404_5613_1_2660 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_2522 i K d B z m))

private theorem ec60404_5613_1_2678 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 88544371553805847756799)) ec60404_5613_1_1476) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1476 Bool.false (nat_lit 88544371553805847756799) (ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_2001 m) (ec60404_5613_1_2028 m) ec60404_5613_1_1182 ec60404_5613_1_1260 (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_770 (ec60404_5613_1_2001 m) (ec60404_5613_1_2459 i K d B z m) (ec60404_5613_1_2650 i K d B z m)) (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_899 (ec60404_5613_1_2028 m) (ec60404_5613_1_2517 i K d B z m) (ec60404_5613_1_2519 i K d B z m)) (ec60404_5613_1_2245 m))

private theorem ec60404_5613_1_2679 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1170 (nat_lit 0)) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2677 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2059 d z m) Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_5613_1_2059 d z m) ec60404_5613_1_171 Bool.false (nat_lit 0) (nat_lit 1) ec60404_5613_1_113))

private theorem ec60404_5613_1_2680 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec60404_5613_1_1595) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1595 Bool.false (nat_lit 112589990684262399) (ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2194 i d B z m) ec60404_5613_1_1246 ec60404_5613_1_1491 (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_882 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2506 i K d B z m) (ec60404_5613_1_2598 i K d B z m)) (ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_125 i) (ec60404_5613_1_2181 i d B z m) ec60404_5613_1_1231 ec60404_5613_1_1251 (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_865 (ec60404_5613_1_125 i) (ec60404_5613_1_2504 i K d B z m) (ec60404_5613_1_2608 i K d B z m)) (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_893 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2512 i K d B z m) (ec60404_5613_1_2588 i K d B z m))) (ec60404_5613_1_2425 i d hi B z m))

private theorem ec60404_5613_1_2682 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2096 d z m) ec60404_5613_1_1222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2096 d z m)) (Nat.add ec60404_5613_1_1160 ec60404_5613_1_1222) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2096 d z m) ec60404_5613_1_1160 ec60404_5613_1_1222 (ec60404_5613_1_2667 i K d B z m)

private theorem ec60404_5613_1_2683 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2111 i d z m) ec60404_5613_1_1200 → @Eq Real (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2111 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1164 ec60404_5613_1_1200) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2111 i d z m) ec60404_5613_1_1164 ec60404_5613_1_1200 (ec60404_5613_1_2666 i K d B z m)

private theorem ec60404_5613_1_2687 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 675539944105574399)) ec60404_5613_1_1475) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1475 Bool.false (nat_lit 675539944105574399) (ec60404_5613_1_2675 i K d B z m)

private theorem ec60404_5613_1_2688 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2022 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_706) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_706 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2428 i K d B z m) (ec60404_5613_1_2665 i K d B z m)

private theorem ec60404_5613_1_2689 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2022 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_706) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_706 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2428 i K d B z m) (ec60404_5613_1_2665 i K d B z m)

private theorem ec60404_5613_1_2690 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_706 (ec60404_5613_1_2428 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_706 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2428 i K d B z m) (ec60404_5613_1_2665 i K d B z m)

private theorem ec60404_5613_1_2691 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2113 i d z m) ec60404_5613_1_483) (Nat.add ec60404_5613_1_1023 ec60404_5613_1_838) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_2113 i d z m) ec60404_5613_1_483 ec60404_5613_1_1023 ec60404_5613_1_838 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_669 (ec60404_5613_1_2113 i d z m) (ec60404_5613_1_2414 i K d B z m) (ec60404_5613_1_2591 i K d B z m)) (ec60404_5613_1_2481 i K d B z m (nat_lit 3) (ec60404_5613_1_2656 i K d B z m))

private theorem ec60404_5613_1_2692 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 900719925474099199)) ec60404_5613_1_1174) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1174 Bool.false (nat_lit 900719925474099199) (ec60404_5613_1_2679 i K d B z m)

private theorem ec60404_5613_1_2695 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2215 i d B z m)) (ec60404_5613_1_747 ec60404_5613_1_630) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (Nat.add (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) (Nat.mul (Nat.succ n) (Nat.add (ec60404_5613_1_747 ec60404_5613_1_630) (Nat.add ec60404_5613_1_1023 ec60404_5613_1_838))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) Bool.true → @LT.lt Real Real.instLT (ec60404_5613_1_2137 i d z m) (ec60404_5613_1_2215 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) (ec60404_5613_1_2137 i d z m) (ec60404_5613_1_2215 i d B z m) (Nat.add ec60404_5613_1_1023 ec60404_5613_1_838) (ec60404_5613_1_747 ec60404_5613_1_630) (ec60404_5613_1_2691 i K d B z m)

private theorem ec60404_5613_1_2698 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1482 ec60404_5613_1_1336) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1482 ec60404_5613_1_1336 Bool.false Bool.false (ec60404_5613_1_2687 i K d B z m)

private theorem ec60404_5613_1_2699 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2081 d z m) (ec60404_5613_1_450 i)) (Nat.add ec60404_5613_1_811 ec60404_5613_1_1015) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_2081 d z m) (ec60404_5613_1_450 i) ec60404_5613_1_811 ec60404_5613_1_1015 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_66 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_574 d) (ec60404_5613_1_2655 i K d B z m)) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_640 (ec60404_5613_1_450 i) (ec60404_5613_1_2403 i K d B z m) (ec60404_5613_1_2596 i K d B z m))

private theorem ec60404_5613_1_2700 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2022 z m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1157 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_2022 z m) ec60404_5613_1_175 ec60404_5613_1_1157 ec60404_5613_1_922 (ec60404_5613_1_2689 i K d B z m)

private theorem ec60404_5613_1_2701 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2018 z m) ec60404_5613_1_936 → @Eq Real (ec60404_5613_1_2018 z m) (ec60404_5613_1_2022 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1154 ec60404_5613_1_936) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_2022 z m) (ec60404_5613_1_2018 z m) ec60404_5613_1_1154 ec60404_5613_1_936 (ec60404_5613_1_2688 i K d B z m)

private theorem ec60404_5613_1_2703 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1583 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1194 ec60404_5613_1_1583) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1194 ec60404_5613_1_1583 Bool.false Bool.false (ec60404_5613_1_2692 i K d B z m)

private theorem ec60404_5613_1_2704 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1796 z) (ec60404_5613_1_1807 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_920 ec60404_5613_1_938) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2477 i K d B z m (ec60404_5613_1_1807 z) (ec60404_5613_1_1796 z) ec60404_5613_1_920 ec60404_5613_1_938 (ec60404_5613_1_2483 i K d B z m (nat_lit 54) (ec60404_5613_1_2639 i K d B z m)) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_536 (ec60404_5613_1_1796 z) (ec60404_5613_1_2336 i K d B z m) (ec60404_5613_1_2628 i K d B z m))

private theorem ec60404_5613_1_2705 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_920 ec60404_5613_1_938) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2704 i K d B z m (ec60404_5613_1_1839 z)

private theorem ec60404_5613_1_2706 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2085 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_689) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_689 (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_2407 i K d B z m) (ec60404_5613_1_2690 i K d B z m)

private theorem ec60404_5613_1_2707 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2085 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_689) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_689 (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_2407 i K d B z m) (ec60404_5613_1_2690 i K d B z m)

private theorem ec60404_5613_1_2708 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_689 (ec60404_5613_1_2407 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_689 (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_2407 i K d B z m) (ec60404_5613_1_2690 i K d B z m)

private theorem ec60404_5613_1_2709 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1813 z) (ec60404_5613_1_1814 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_903 ec60404_5613_1_934) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_1813 z) (ec60404_5613_1_1814 z) ec60404_5613_1_903 ec60404_5613_1_934 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_440 (ec60404_5613_1_1813 z) (ec60404_5613_1_2265 i K d B z m) (ec60404_5613_1_2638 i K d B z m)) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_536 (ec60404_5613_1_1796 z) (ec60404_5613_1_2336 i K d B z m) (ec60404_5613_1_2628 i K d B z m))

private theorem ec60404_5613_1_2710 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_903 ec60404_5613_1_934) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2709 i K d B z m (ec60404_5613_1_1810 z)

private theorem ec60404_5613_1_2715 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2055 z m) (ec60404_5613_1_2070 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1309 ec60404_5613_1_992) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2477 i K d B z m (ec60404_5613_1_2070 z m) (ec60404_5613_1_2055 z m) ec60404_5613_1_1309 ec60404_5613_1_992 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_2465 i K d B z m) (ec60404_5613_1_1797 z) (ec60404_5613_1_2028 m) ec60404_5613_1_870 ec60404_5613_1_1054 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_377 (ec60404_5613_1_1797 z) (ec60404_5613_1_2214 i d z m) (ec60404_5613_1_2645 i K d B z m)) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_715 (ec60404_5613_1_2028 m) (ec60404_5613_1_2458 i K d B z m) (ec60404_5613_1_2467 i K d B z m))) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_620 (ec60404_5613_1_2055 z m) (ec60404_5613_1_2369 i K d B z m) (ec60404_5613_1_2607 i K d B z m))

private theorem ec60404_5613_1_2716 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) ec60404_5613_1_1288) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1288 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2705 i K d B z m)

private theorem ec60404_5613_1_2717 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) ec60404_5613_1_1273) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1273 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2710 i K d B z m)

private theorem ec60404_5613_1_2718 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1309 ec60404_5613_1_992) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2715 i K d B z m (ec60404_5613_1_2373 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2719 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2091 i d z m)) ec60404_5613_1_1450 → @Eq Real (ec60404_5613_1_2085 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2091 i d z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1146 ec60404_5613_1_1450) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_2085 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2091 i d z m)) ec60404_5613_1_1146 ec60404_5613_1_1450 (ec60404_5613_1_2707 i K d B z m)

private theorem ec60404_5613_1_2720 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1255 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1295 ec60404_5613_1_1255) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1295 ec60404_5613_1_1255 Bool.false Bool.false (ec60404_5613_1_2716 i K d B z m)

private theorem ec60404_5613_1_2722 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1284 ec60404_5613_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1284 ec60404_5613_1_1510 Bool.false Bool.false (ec60404_5613_1_2717 i K d B z m)

private theorem ec60404_5613_1_2723 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_678 (ec60404_5613_1_2398 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_678 (ec60404_5613_1_2017 m) (ec60404_5613_1_2398 i K d B z m) (ec60404_5613_1_2708 i K d B z m)

private theorem ec60404_5613_1_2724 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2017 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_678) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_678 (ec60404_5613_1_2017 m) (ec60404_5613_1_2398 i K d B z m) (ec60404_5613_1_2708 i K d B z m)

private theorem ec60404_5613_1_2725 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2017 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_678) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_678 (ec60404_5613_1_2017 m) (ec60404_5613_1_2398 i K d B z m) (ec60404_5613_1_2708 i K d B z m)

private theorem ec60404_5613_1_2726 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) ec60404_5613_1_1453) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1453 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2718 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2728 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_1823 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_895 ec60404_5613_1_926) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_1823 z) ec60404_5613_1_895 ec60404_5613_1_926 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_415 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2242 i K d z m) (ec60404_5613_1_2641 i K d B z m)) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_520 (ec60404_5613_1_1823 z) (ec60404_5613_1_2323 i K d B z m) (ec60404_5613_1_2632 i K d B z m))

private theorem ec60404_5613_1_2729 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_895 ec60404_5613_1_926) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2728 i K d B z m (ec60404_5613_1_2007 i K d B z genericMarker)

private theorem ec60404_5613_1_2732 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1610 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1456 ec60404_5613_1_1610) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1456 ec60404_5613_1_1610 Bool.false Bool.false (ec60404_5613_1_2726 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2734 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 983039)) ec60404_5613_1_1265) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1265 Bool.true (nat_lit 983039) (ec60404_5613_1_2729 i K d B z genericMarker m)

private theorem ec60404_5613_1_2736 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_2017 m))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1141) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_2017 m) ec60404_5613_1_1141 (nat_lit 65536) (ec60404_5613_1_2724 i K d B z m)

private theorem ec60404_5613_1_2738 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1391 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1269 ec60404_5613_1_1391) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1269 ec60404_5613_1_1391 Bool.true Bool.false (ec60404_5613_1_2734 i K d B z genericMarker m)

private theorem ec60404_5613_1_2739 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_643 (ec60404_5613_1_2393 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_643 (ec60404_5613_1_1975 m) (ec60404_5613_1_2393 i K d B z m) (ec60404_5613_1_2723 i K d B z m)

private theorem ec60404_5613_1_2740 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1975 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_643) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_643 (ec60404_5613_1_1975 m) (ec60404_5613_1_2393 i K d B z m) (ec60404_5613_1_2723 i K d B z m)

private theorem ec60404_5613_1_2741 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1975 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_643) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_643 (ec60404_5613_1_1975 m) (ec60404_5613_1_2393 i K d B z m) (ec60404_5613_1_2723 i K d B z m)

private theorem ec60404_5613_1_2744 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2081 d z m) (ec60404_5613_1_2075 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_813 ec60404_5613_1_969) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_2081 d z m) (ec60404_5613_1_2075 d z m) ec60404_5613_1_813 ec60404_5613_1_969 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_66 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_574 d) (ec60404_5613_1_2655 i K d B z m)) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_587 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2349 i K d B z m) (ec60404_5613_1_2617 i K d B z m))

private theorem ec60404_5613_1_2749 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2021 m) ec60404_5613_1_1357 → @LT.lt Real Real.instLT (ec60404_5613_1_2063 m) (ec60404_5613_1_2021 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1145 ec60404_5613_1_1357) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_2063 m) (ec60404_5613_1_2021 m) ec60404_5613_1_1145 ec60404_5613_1_1357 (ec60404_5613_1_2736 i K d B z m)

private theorem ec60404_5613_1_2753 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_813 ec60404_5613_1_969) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2744 i K d B z m (ec60404_5613_1_2463 d z m)

private theorem ec60404_5613_1_2755 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1975 m))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1126) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_1975 m) ec60404_5613_1_1126 (nat_lit 65536) (ec60404_5613_1_2740 i K d B z m)

private theorem ec60404_5613_1_2756 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1975 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1124 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_1975 m) ec60404_5613_1_175 ec60404_5613_1_1124 ec60404_5613_1_922 (ec60404_5613_1_2741 i K d B z m)

private theorem ec60404_5613_1_2760 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_633 (ec60404_5613_1_2392 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_633 ec60404_5613_1_486 (ec60404_5613_1_2392 i K d B z m) (ec60404_5613_1_2739 i K d B z m)

private theorem ec60404_5613_1_2761 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) ec60404_5613_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_633) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_633 ec60404_5613_1_486 (ec60404_5613_1_2392 i K d B z m) (ec60404_5613_1_2739 i K d B z m)

private theorem ec60404_5613_1_2762 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_486) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_633) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_633 ec60404_5613_1_486 (ec60404_5613_1_2392 i K d B z m) (ec60404_5613_1_2739 i K d B z m)

private theorem ec60404_5613_1_2764 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) ec60404_5613_1_1242) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1242 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2753 i K d B z m)

private theorem ec60404_5613_1_2767 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1218 ec60404_5613_1_1200) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2529 i K d B z m (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) ec60404_5613_1_1218 ec60404_5613_1_1200 (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_851 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2499 i K d B z m) (ec60404_5613_1_2627 i K d B z m)) (ec60404_5613_1_2649 i K d B z m)

private theorem ec60404_5613_1_2769 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1981 m) ec60404_5613_1_1351 → @LT.lt Real Real.instLT (ec60404_5613_1_2020 m) (ec60404_5613_1_1981 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1133 ec60404_5613_1_1351) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_2020 m) (ec60404_5613_1_1981 m) ec60404_5613_1_1133 ec60404_5613_1_1351 (ec60404_5613_1_2755 i K d B z m)

private theorem ec60404_5613_1_2770 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1797 z) (ec60404_5613_1_1805 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_916 ec60404_5613_1_866) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2477 i K d B z m (ec60404_5613_1_1805 z) (ec60404_5613_1_1797 z) ec60404_5613_1_916 ec60404_5613_1_866 (ec60404_5613_1_2483 i K d B z m (nat_lit 44) (ec60404_5613_1_2639 i K d B z m)) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_377 (ec60404_5613_1_1797 z) (ec60404_5613_1_2214 i d z m) (ec60404_5613_1_2645 i K d B z m))

private theorem ec60404_5613_1_2771 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_916 ec60404_5613_1_866) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2770 i K d B z m (ec60404_5613_1_1838 z)

private theorem ec60404_5613_1_2773 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_481 ec60404_5613_1_954 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_486 ec60404_5613_1_481) (Nat.add ec60404_5613_1_1120 ec60404_5613_1_954) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m ec60404_5613_1_486 ec60404_5613_1_481 ec60404_5613_1_1120 ec60404_5613_1_954 (ec60404_5613_1_2761 i K d B z m)

private theorem ec60404_5613_1_2774 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2113 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2081 d z m) (ec60404_5613_1_450 i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1024 ec60404_5613_1_1268) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_2113 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2081 d z m) (ec60404_5613_1_450 i)) ec60404_5613_1_1024 ec60404_5613_1_1268 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_669 (ec60404_5613_1_2113 i d z m) (ec60404_5613_1_2414 i K d B z m) (ec60404_5613_1_2591 i K d B z m)) (ec60404_5613_1_2699 i K d B z m)

private theorem ec60404_5613_1_2776 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_616 (ec60404_5613_1_2387 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_616 (ec60404_5613_1_1946 m) (ec60404_5613_1_2387 i K d B z m) (ec60404_5613_1_2760 i K d B z m)

private theorem ec60404_5613_1_2777 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1946 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_616) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_616 (ec60404_5613_1_1946 m) (ec60404_5613_1_2387 i K d B z m) (ec60404_5613_1_2760 i K d B z m)

private theorem ec60404_5613_1_2778 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1946 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_616) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_616 (ec60404_5613_1_1946 m) (ec60404_5613_1_2387 i K d B z m) (ec60404_5613_1_2760 i K d B z m)

private theorem ec60404_5613_1_2779 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) ec60404_5613_1_1243) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1243 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2771 i K d B z m)

private theorem ec60404_5613_1_2780 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_417 K) ec60404_5613_1_175) (Nat.add ec60404_5613_1_953 ec60404_5613_1_789) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_417 K) ec60404_5613_1_175 ec60404_5613_1_953 ec60404_5613_1_789 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_564 (ec60404_5613_1_417 K) (ec60404_5613_1_2347 i K d B z m) (ec60404_5613_1_2622 i K d B z m)) (ec60404_5613_1_2663 i K d B z m)

private theorem ec60404_5613_1_2781 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1024 ec60404_5613_1_1268) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2774 i K d B z m ((ec60404_5613_1_2103 i d z m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_5613_1_2103 i d z m).1 (ec60404_5613_1_2390 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_1916 i hi)))

private theorem ec60404_5613_1_2782 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_52 K)) (ec60404_5613_1_1964 i K d B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_888 ec60404_5613_1_891) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2476 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_52 K)) (ec60404_5613_1_1964 i K d B) ec60404_5613_1_888 ec60404_5613_1_891 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_52 K) ec60404_5613_1_881 (nat_lit 1048576) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_407 (ec60404_5613_1_52 K) (ec60404_5613_1_2239 i d z m) (ec60404_5613_1_2644 i K d B z m))) (ec60404_5613_1_2643 i K d B z m)

private theorem ec60404_5613_1_2784 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_888 ec60404_5613_1_891) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2782 i K d B z m (ec60404_5613_1_1970 i K d B (ec60404_5613_1_52 K) (ec60404_5613_1_1967 i K d B (ec60404_5613_1_109 K) (ec60404_5613_1_477 d B) (ec60404_5613_1_1361 i K d B))).1

private theorem ec60404_5613_1_2785 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1218 ec60404_5613_1_1200) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2767 i K d B z m (ec60404_5613_1_2557 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2786 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2055 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2228 i K d B z m) ec60404_5613_1_467) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_988 ec60404_5613_1_1292) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2476 i K d B z m (ec60404_5613_1_2055 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2228 i K d B z m) ec60404_5613_1_467) ec60404_5613_1_988 ec60404_5613_1_1292 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_620 (ec60404_5613_1_2055 z m) (ec60404_5613_1_2369 i K d B z m) (ec60404_5613_1_2607 i K d B z m)) (ec60404_5613_1_2676 i K d B z m)

private theorem ec60404_5613_1_2787 :
    ∀ (i K d : Nat) (B : Real) (z m n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (Nat.add (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) (Nat.mul (Nat.succ n) (Nat.add (ec60404_5613_1_747 ec60404_5613_1_630) (Nat.add ec60404_5613_1_1023 ec60404_5613_1_838))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) Bool.true → @LT.lt Real Real.instLT (ec60404_5613_1_2137 i d z m) (ec60404_5613_1_2215 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2695 i K d B z m (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_630 (ec60404_5613_1_2215 i d B z m) (ec60404_5613_1_2379 i K d B z m) (ec60404_5613_1_2602 i K d B z m))

private theorem ec60404_5613_1_2788 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (Nat.add (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) (Nat.add (ec60404_5613_1_747 ec60404_5613_1_630) (Nat.add ec60404_5613_1_1023 ec60404_5613_1_838))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) Bool.true → @LT.lt Real Real.instLT (ec60404_5613_1_2137 i d z m) (ec60404_5613_1_2215 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2787 i K d B z m (nat_lit 22517998136852479)

private theorem ec60404_5613_1_2789 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) ec60404_5613_1_1440) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1440 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2781 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2790 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) Bool.true → @LT.lt Real Real.instLT (ec60404_5613_1_2137 i d z m) (ec60404_5613_1_2215 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2788 i K d B z m (@Eq.refl Bool Bool.true)

private theorem ec60404_5613_1_2791 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_412 i) ec60404_5613_1_175) (Nat.add ec60404_5613_1_948 ec60404_5613_1_789) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_412 i) ec60404_5613_1_175 ec60404_5613_1_948 ec60404_5613_1_789 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_547 (ec60404_5613_1_412 i) (ec60404_5613_1_2342 i K d B z m) (ec60404_5613_1_2625 i K d B z m)) (ec60404_5613_1_2663 i K d B z m)

private theorem ec60404_5613_1_2792 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 327679)) ec60404_5613_1_1233) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1233 Bool.false (nat_lit 327679) (ec60404_5613_1_2784 i K d B z m)

private theorem ec60404_5613_1_2796 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_486) ec60404_5613_1_1113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_486)) (Nat.add ec60404_5613_1_1104 ec60404_5613_1_1113) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2536 i K d B z m ec60404_5613_1_486 ec60404_5613_1_1104 ec60404_5613_1_1113 (ec60404_5613_1_2778 i K d B z m)

private theorem ec60404_5613_1_2797 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1108 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_1946 m) ec60404_5613_1_175 ec60404_5613_1_1108 ec60404_5613_1_922 (ec60404_5613_1_2777 i K d B z m)

private theorem ec60404_5613_1_2798 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1940 m)) ec60404_5613_1_1050 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) (ec60404_5613_1_1940 m))) (Nat.add ec60404_5613_1_1104 ec60404_5613_1_1050) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2536 i K d B z m (ec60404_5613_1_1940 m) ec60404_5613_1_1104 ec60404_5613_1_1050 (ec60404_5613_1_2778 i K d B z m)

private theorem ec60404_5613_1_2799 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1211 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1446 ec60404_5613_1_1211) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1446 ec60404_5613_1_1211 Bool.false Bool.true (ec60404_5613_1_2789 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2800 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1985 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_613) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_613 (ec60404_5613_1_1985 m) (ec60404_5613_1_2380 i K d B z m) (ec60404_5613_1_2776 i K d B z m)

private theorem ec60404_5613_1_2801 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1985 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_613) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_613 (ec60404_5613_1_1985 m) (ec60404_5613_1_2380 i K d B z m) (ec60404_5613_1_2776 i K d B z m)

private theorem ec60404_5613_1_2802 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_613 (ec60404_5613_1_2380 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_613 (ec60404_5613_1_1985 m) (ec60404_5613_1_2380 i K d B z m) (ec60404_5613_1_2776 i K d B z m)

private theorem ec60404_5613_1_2803 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1333 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1249 ec60404_5613_1_1333) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1249 ec60404_5613_1_1333 Bool.false Bool.true (ec60404_5613_1_2792 i K d B z m)

private theorem ec60404_5613_1_2804 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_421 d) (ec60404_5613_1_1813 z)) (Nat.add ec60404_5613_1_832 ec60404_5613_1_900) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_421 d) (ec60404_5613_1_1813 z) ec60404_5613_1_832 ec60404_5613_1_900 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_225 (ec60404_5613_1_421 d) (ec60404_5613_1_2152 d z m) (ec60404_5613_1_2653 i K d B z m)) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_440 (ec60404_5613_1_1813 z) (ec60404_5613_1_2265 i K d B z m) (ec60404_5613_1_2638 i K d B z m))

private theorem ec60404_5613_1_2805 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_119 i) (ec60404_5613_1_1964 i K d B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_869 ec60404_5613_1_891) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2476 i K d B z m (ec60404_5613_1_119 i) (ec60404_5613_1_1964 i K d B) ec60404_5613_1_869 ec60404_5613_1_891 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_54 i) ec60404_5613_1_858 (nat_lit 1048576) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_350 (ec60404_5613_1_54 i) (ec60404_5613_1_2182 d z m) (ec60404_5613_1_2647 i K d B z m))) (ec60404_5613_1_2643 i K d B z m)

private theorem ec60404_5613_1_2806 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_869 ec60404_5613_1_891) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2805 i K d B z m (ec60404_5613_1_1969 i K d B)

private theorem ec60404_5613_1_2807 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 788129934789836799)) ec60404_5613_1_1467) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1467 Bool.false (nat_lit 788129934789836799) (ec60404_5613_1_2785 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2809 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 327679)) ec60404_5613_1_1221) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1221 Bool.false (nat_lit 327679) (ec60404_5613_1_2806 i K d B z m)

private theorem ec60404_5613_1_2810 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_52 K) ec60404_5613_1_187) (Nat.add ec60404_5613_1_885 ec60404_5613_1_850) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_52 K) ec60404_5613_1_187 ec60404_5613_1_885 ec60404_5613_1_850 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_407 (ec60404_5613_1_52 K) (ec60404_5613_1_2239 i d z m) (ec60404_5613_1_2644 i K d B z m)) (ec60404_5613_1_2652 i K d B z m)

private theorem ec60404_5613_1_2811 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1985 m))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1098) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_1985 m) ec60404_5613_1_1098 (nat_lit 65536) (ec60404_5613_1_2800 i K d B z m)

private theorem ec60404_5613_1_2813 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1469 ec60404_5613_1_1463) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1469 ec60404_5613_1_1463 Bool.false Bool.true (ec60404_5613_1_2807 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2814 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_581 (ec60404_5613_1_2376 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_581 (ec60404_5613_1_1796 z) (ec60404_5613_1_2376 i K d B z m) (ec60404_5613_1_2802 i K d B z m)

private theorem ec60404_5613_1_2815 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1796 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_581) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_581 (ec60404_5613_1_1796 z) (ec60404_5613_1_2376 i K d B z m) (ec60404_5613_1_2802 i K d B z m)

private theorem ec60404_5613_1_2816 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1796 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_581) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_581 (ec60404_5613_1_1796 z) (ec60404_5613_1_2376 i K d B z m) (ec60404_5613_1_2802 i K d B z m)

private theorem ec60404_5613_1_2819 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1802 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_914 ec60404_5613_1_789) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_1802 z) ec60404_5613_1_175 ec60404_5613_1_914 ec60404_5613_1_789 (ec60404_5613_1_2637 i K d B z m) (ec60404_5613_1_2663 i K d B z m)

private theorem ec60404_5613_1_2820 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_793 ec60404_5613_1_914) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m ec60404_5613_1_180 (ec60404_5613_1_1802 z) ec60404_5613_1_793 ec60404_5613_1_914 (ec60404_5613_1_2472 i K d B z m ec60404_5613_1_127 ec60404_5613_1_764 (nat_lit 18446744073709551616) (ec60404_5613_1_2466 i K d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10671255026640630214788821317000108858408960)) (ec60404_5613_1_2659 i K d B z m))) (ec60404_5613_1_2637 i K d B z m)

private theorem ec60404_5613_1_2821 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_793 ec60404_5613_1_914) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2820 i K d B z m (ec60404_5613_1_2009 i K d B z genericMarker)

private theorem ec60404_5613_1_2822 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1990 m) ec60404_5613_1_1345 → @LT.lt Real Real.instLT (ec60404_5613_1_2027 m) (ec60404_5613_1_1990 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1106 ec60404_5613_1_1345) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_2027 m) (ec60404_5613_1_1990 m) ec60404_5613_1_1106 ec60404_5613_1_1345 (ec60404_5613_1_2811 i K d B z m)

private theorem ec60404_5613_1_2823 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_54 i) ec60404_5613_1_187) (Nat.add ec60404_5613_1_857 ec60404_5613_1_850) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_54 i) ec60404_5613_1_187 ec60404_5613_1_857 ec60404_5613_1_850 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_350 (ec60404_5613_1_54 i) (ec60404_5613_1_2182 d z m) (ec60404_5613_1_2647 i K d B z m)) (ec60404_5613_1_2652 i K d B z m)

private theorem ec60404_5613_1_2824 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1796 z))) ec60404_5613_1_1088 :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1796 z) ec60404_5613_1_1088 (ec60404_5613_1_2816 i K d B z m)

private theorem ec60404_5613_1_2825 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1796 z))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1089) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_1796 z) ec60404_5613_1_1089 (nat_lit 65536) (ec60404_5613_1_2815 i K d B z m)

private theorem ec60404_5613_1_2826 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 144622473537882884669424)) ec60404_5613_1_1198) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1198 Bool.true (nat_lit 144622473537882884669424) (ec60404_5613_1_2821 i K d B z genericMarker m)

private theorem ec60404_5613_1_2830 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_906 ec60404_5613_1_789) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_1752 z) ec60404_5613_1_175 ec60404_5613_1_906 ec60404_5613_1_789 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_475 (ec60404_5613_1_1752 z) (ec60404_5613_1_2270 i K d B z m) (ec60404_5613_1_2636 i K d B z m)) (ec60404_5613_1_2663 i K d B z m)

private theorem ec60404_5613_1_2831 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_567 (ec60404_5613_1_2368 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_567 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2368 i K d B z m) (ec60404_5613_1_2814 i K d B z m)

private theorem ec60404_5613_1_2832 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1983 i K d B z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_567) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_567 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2368 i K d B z m) (ec60404_5613_1_2814 i K d B z m)

private theorem ec60404_5613_1_2833 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1983 i K d B z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_567) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_567 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2368 i K d B z m) (ec60404_5613_1_2814 i K d B z m)

private theorem ec60404_5613_1_2834 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_449 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_417 K) ec60404_5613_1_175) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1058 ec60404_5613_1_1226) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_449 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_417 K) ec60404_5613_1_175) ec60404_5613_1_1058 ec60404_5613_1_1226 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_449 K) ec60404_5613_1_1047 (nat_lit 65536) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_702 (ec60404_5613_1_449 K) (ec60404_5613_1_2457 i K d B z m) (ec60404_5613_1_2581 i K d B z m))) (ec60404_5613_1_2780 i K d B z m)

private theorem ec60404_5613_1_2835 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1058 ec60404_5613_1_1226) Bool.true :=
  fun (i K d : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2834 i K d B z m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_417 K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_417 K) (ec60404_5613_1_1918 K hk)))

private theorem ec60404_5613_1_2837 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_401 d)) (ec60404_5613_1_1964 i K d B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_810 ec60404_5613_1_891) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2476 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_401 d)) (ec60404_5613_1_1964 i K d B) ec60404_5613_1_810 ec60404_5613_1_891 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_401 d) ec60404_5613_1_769 (nat_lit 1048576) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_48 (ec60404_5613_1_401 d) ec60404_5613_1_315 (ec60404_5613_1_2658 i K d B z m))) (ec60404_5613_1_2643 i K d B z m)

private theorem ec60404_5613_1_2838 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_810 ec60404_5613_1_891) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2837 i K d B z m (ec60404_5613_1_1970 i K d B (ec60404_5613_1_401 d) (ec60404_5613_1_873 i K d B (ec60404_5613_1_2 B) (ec60404_5613_1_427 d) (ec60404_5613_1_1968 i K d B))).1

private theorem ec60404_5613_1_2839 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1813 z) ec60404_5613_1_1007 → @Eq Real (ec60404_5613_1_1813 z) (ec60404_5613_1_1814 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1088 ec60404_5613_1_1007) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_1814 z) (ec60404_5613_1_1813 z) ec60404_5613_1_1088 ec60404_5613_1_1007 (ec60404_5613_1_2824 i K d B z m)

private theorem ec60404_5613_1_2840 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1800 z) ec60404_5613_1_1349 → @LT.lt Real Real.instLT (ec60404_5613_1_1829 z) (ec60404_5613_1_1800 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1094 ec60404_5613_1_1349) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_1829 z) (ec60404_5613_1_1800 z) ec60404_5613_1_1094 ec60404_5613_1_1349 (ec60404_5613_1_2825 i K d B z m)

private theorem ec60404_5613_1_2841 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec60404_5613_1_1432) Bool.true :=
  fun (i K d : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1432 Bool.true (nat_lit 343597383679) (ec60404_5613_1_2835 i K d hk B z m)

private theorem ec60404_5613_1_2842 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2017 m) ec60404_5613_1_1139 → @LT.lt Real Real.instLT (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2017 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1083 ec60404_5613_1_1139) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2017 m) ec60404_5613_1_1083 ec60404_5613_1_1139 (ec60404_5613_1_2832 i K d B z m)

private theorem ec60404_5613_1_2843 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2096 d z m)) (Nat.add ec60404_5613_1_1160 ec60404_5613_1_1222) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2682 i K d B z m (ec60404_5613_1_2634 i K d B z m)

private theorem ec60404_5613_1_2844 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_552 (ec60404_5613_1_2363 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_552 (ec60404_5613_1_1763 z) (ec60404_5613_1_2363 i K d B z m) (ec60404_5613_1_2831 i K d B z m)

private theorem ec60404_5613_1_2845 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1763 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_552) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_552 (ec60404_5613_1_1763 z) (ec60404_5613_1_2363 i K d B z m) (ec60404_5613_1_2831 i K d B z m)

private theorem ec60404_5613_1_2846 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1763 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_552) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_552 (ec60404_5613_1_1763 z) (ec60404_5613_1_2363 i K d B z m) (ec60404_5613_1_2831 i K d B z m)

private theorem ec60404_5613_1_2847 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 327679)) ec60404_5613_1_1178) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1178 Bool.false (nat_lit 327679) (ec60404_5613_1_2838 i K d B z m)

private theorem ec60404_5613_1_2848 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1594 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1436 ec60404_5613_1_1594) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1436 ec60404_5613_1_1594 Bool.true Bool.true (ec60404_5613_1_2841 i K d hk B z m)

private theorem ec60404_5613_1_2850 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1588 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1189 ec60404_5613_1_1588) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1189 ec60404_5613_1_1588 Bool.false Bool.true (ec60404_5613_1_2847 i K d B z m)

private theorem ec60404_5613_1_2851 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_1763 z))) (Nat.mul (nat_lit 1048576) ec60404_5613_1_1073) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_1763 z) ec60404_5613_1_1073 (nat_lit 1048576) (ec60404_5613_1_2845 i K d B z m)

private theorem ec60404_5613_1_2852 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1763 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1077 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_1763 z) ec60404_5613_1_175 ec60404_5613_1_1077 ec60404_5613_1_922 (ec60404_5613_1_2846 i K d B z m)

private theorem ec60404_5613_1_2855 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1943 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_529) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_529 (ec60404_5613_1_1943 m) (ec60404_5613_1_2355 i K d B z m) (ec60404_5613_1_2844 i K d B z m)

private theorem ec60404_5613_1_2856 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1943 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_529) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_529 (ec60404_5613_1_1943 m) (ec60404_5613_1_2355 i K d B z m) (ec60404_5613_1_2844 i K d B z m)

private theorem ec60404_5613_1_2857 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_529 (ec60404_5613_1_2355 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_529 (ec60404_5613_1_1943 m) (ec60404_5613_1_2355 i K d B z m) (ec60404_5613_1_2844 i K d B z m)

private theorem ec60404_5613_1_2861 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2110 i d z m) (ec60404_5613_1_2203 i d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1183 ec60404_5613_1_1206) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_2110 i d z m) (ec60404_5613_1_2203 i d B z m) ec60404_5613_1_1183 ec60404_5613_1_1206 (ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_2091 i d z m) ec60404_5613_1_1172 (nat_lit 8) (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_763 (ec60404_5613_1_2091 i d z m) (ec60404_5613_1_2456 i K d B z m) (ec60404_5613_1_2657 i K d B z m))) (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_824 (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2487 i K d B z m) (ec60404_5613_1_2640 i K d B z m))

private theorem ec60404_5613_1_2862 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1983 i K d B z) ec60404_5613_1_1084 → @LE.le Real Real.instLE (ec60404_5613_1_1794 z) (ec60404_5613_1_1983 i K d B z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1081 ec60404_5613_1_1084) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2529 i K d B z m (ec60404_5613_1_1794 z) (ec60404_5613_1_1983 i K d B z) ec60404_5613_1_1081 ec60404_5613_1_1084 (ec60404_5613_1_2851 i K d B z m)

private theorem ec60404_5613_1_2863 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1943 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1067 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_1943 m) ec60404_5613_1_175 ec60404_5613_1_1067 ec60404_5613_1_922 (ec60404_5613_1_2855 i K d B z m)

private theorem ec60404_5613_1_2864 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1940 m) ec60404_5613_1_1049 → @Eq Real (ec60404_5613_1_1940 m) (ec60404_5613_1_1943 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1065 ec60404_5613_1_1049) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_1943 m) (ec60404_5613_1_1940 m) ec60404_5613_1_1065 ec60404_5613_1_1049 (ec60404_5613_1_2856 i K d B z m)

private theorem ec60404_5613_1_2865 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1823 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_525) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_525 (ec60404_5613_1_1823 z) (ec60404_5613_1_2351 i K d B z m) (ec60404_5613_1_2857 i K d B z m)

private theorem ec60404_5613_1_2866 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_525 (ec60404_5613_1_2351 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_525 (ec60404_5613_1_1823 z) (ec60404_5613_1_2351 i K d B z m) (ec60404_5613_1_2857 i K d B z m)

private theorem ec60404_5613_1_2867 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1823 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_525) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_525 (ec60404_5613_1_1823 z) (ec60404_5613_1_2351 i K d B z m) (ec60404_5613_1_2857 i K d B z m)

private theorem ec60404_5613_1_2868 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_450 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_412 i) ec60404_5613_1_175) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1027 ec60404_5613_1_1219) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_450 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_412 i) ec60404_5613_1_175) ec60404_5613_1_1027 ec60404_5613_1_1219 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_450 i) ec60404_5613_1_1009 (nat_lit 65536) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_640 (ec60404_5613_1_450 i) (ec60404_5613_1_2403 i K d B z m) (ec60404_5613_1_2596 i K d B z m))) (ec60404_5613_1_2791 i K d B z m)

private theorem ec60404_5613_1_2869 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1027 ec60404_5613_1_1219) Bool.true :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2868 i K d B z m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_412 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_412 i) (ec60404_5613_1_1916 i hi)))

private theorem ec60404_5613_1_2871 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec60404_5613_1_1425) Bool.true :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1425 Bool.true (nat_lit 343597383679) (ec60404_5613_1_2869 i K d hi B z m)

private theorem ec60404_5613_1_2872 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1823 z))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1061) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_1823 z) ec60404_5613_1_1061 (nat_lit 65536) (ec60404_5613_1_2867 i K d B z m)

private theorem ec60404_5613_1_2873 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1940 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_513) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_513 (ec60404_5613_1_1940 m) (ec60404_5613_1_2346 i K d B z m) (ec60404_5613_1_2866 i K d B z m)

private theorem ec60404_5613_1_2874 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1940 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_513) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_513 (ec60404_5613_1_1940 m) (ec60404_5613_1_2346 i K d B z m) (ec60404_5613_1_2866 i K d B z m)

private theorem ec60404_5613_1_2875 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_513 (ec60404_5613_1_2346 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_513 (ec60404_5613_1_1940 m) (ec60404_5613_1_2346 i K d B z m) (ec60404_5613_1_2866 i K d B z m)

private theorem ec60404_5613_1_2883 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_5613_1_482 ec60404_5613_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_831 ec60404_5613_1_797) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m ec60404_5613_1_482 ec60404_5613_1_173 ec60404_5613_1_831 ec60404_5613_1_797 (ec60404_5613_1_2472 i K d B z m ec60404_5613_1_445 ec60404_5613_1_820 (nat_lit 100) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_168 ec60404_5613_1_445 (ec60404_5613_1_2136 d z m) (ec60404_5613_1_2654 i K d B z m))) (ec60404_5613_1_2479 i K d B z m (nat_lit 70) (ec60404_5613_1_2661 i K d B z m))

private theorem ec60404_5613_1_2884 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_831 ec60404_5613_1_797) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2883 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_5613_1_2885 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1826 z) ec60404_5613_1_1327 → @LT.lt Real Real.instLT (ec60404_5613_1_1840 z) (ec60404_5613_1_1826 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1066 ec60404_5613_1_1327) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_1840 z) (ec60404_5613_1_1826 z) ec60404_5613_1_1066 ec60404_5613_1_1327 (ec60404_5613_1_2872 i K d B z m)

private theorem ec60404_5613_1_2886 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1802 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_480) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_480 (ec60404_5613_1_1802 z) (ec60404_5613_1_2343 i K d B z m) (ec60404_5613_1_2875 i K d B z m)

private theorem ec60404_5613_1_2887 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_480 (ec60404_5613_1_2343 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_480 (ec60404_5613_1_1802 z) (ec60404_5613_1_2343 i K d B z m) (ec60404_5613_1_2875 i K d B z m)

private theorem ec60404_5613_1_2888 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1802 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_480) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_480 (ec60404_5613_1_1802 z) (ec60404_5613_1_2343 i K d B z m) (ec60404_5613_1_2875 i K d B z m)

private theorem ec60404_5613_1_2889 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 1125899906842623)) ec60404_5613_1_1128) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1128 Bool.true (nat_lit 1125899906842623) (ec60404_5613_1_2884 i K d B z m)

private theorem ec60404_5613_1_2890 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2465 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_401 d) ec60404_5613_1_175) (Nat.add ec60404_5613_1_777 ec60404_5613_1_789) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_401 d) ec60404_5613_1_175 ec60404_5613_1_777 ec60404_5613_1_789 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_48 (ec60404_5613_1_401 d) ec60404_5613_1_315 (ec60404_5613_1_2658 i K d B z m)) (ec60404_5613_1_2663 i K d B z m)

private theorem ec60404_5613_1_2891 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2111 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1164 ec60404_5613_1_1200) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2683 i K d B z m (ec60404_5613_1_2649 i K d B z m)

private theorem ec60404_5613_1_2892 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1164 ec60404_5613_1_1200) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2891 i K d B z m (ec60404_5613_1_2117 i d z m)

private theorem ec60404_5613_1_2893 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1927 d z) (ec60404_5613_1_1928 d z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_979 ec60404_5613_1_1210) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_1927 d z) (ec60404_5613_1_1928 d z) ec60404_5613_1_979 ec60404_5613_1_1210 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_605 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2365 i K d B z m) (ec60404_5613_1_2613 i K d B z m)) (ec60404_5613_1_2804 i K d B z m)

private theorem ec60404_5613_1_2894 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_979 ec60404_5613_1_1210) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2893 i K d B z m (ec60404_5613_1_1913 d z (ec60404_5613_1_2002 i K d B z genericMarker))

private theorem ec60404_5613_1_2895 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1802 z))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1038) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_1802 z) ec60404_5613_1_1038 (nat_lit 65536) (ec60404_5613_1_2888 i K d B z m)

private theorem ec60404_5613_1_2896 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1802 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1041 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_1802 z) ec60404_5613_1_175 ec60404_5613_1_1041 ec60404_5613_1_922 (ec60404_5613_1_2886 i K d B z m)

private theorem ec60404_5613_1_2899 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 22517998136852479)) ec60404_5613_1_1399) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1399 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2894 i K d B z genericMarker m)

private theorem ec60404_5613_1_2902 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_448) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_448 (ec60404_5613_1_1752 z) (ec60404_5613_1_2335 i K d B z m) (ec60404_5613_1_2887 i K d B z m)

private theorem ec60404_5613_1_2903 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_448 (ec60404_5613_1_2335 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_448 (ec60404_5613_1_1752 z) (ec60404_5613_1_2335 i K d B z m) (ec60404_5613_1_2887 i K d B z m)

private theorem ec60404_5613_1_2904 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1752 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_448) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_448 (ec60404_5613_1_1752 z) (ec60404_5613_1_2335 i K d B z m) (ec60404_5613_1_2887 i K d B z m)

private theorem ec60404_5613_1_2905 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec60404_5613_1_1452) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1452 Bool.false (nat_lit 112589990684262399) (ec60404_5613_1_2892 i K d B z m)

private theorem ec60404_5613_1_2906 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1478 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1411 ec60404_5613_1_1478) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1411 ec60404_5613_1_1478 Bool.false Bool.false (ec60404_5613_1_2899 i K d B z genericMarker m)

private theorem ec60404_5613_1_2907 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2091 i d z m)) (Nat.add ec60404_5613_1_1167 ec60404_5613_1_1171) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2091 i d z m) ec60404_5613_1_1167 ec60404_5613_1_1171 (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_737 (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2455 i K d B z m) (ec60404_5613_1_2660 i K d B z m)) (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_763 (ec60404_5613_1_2091 i d z m) (ec60404_5613_1_2456 i K d B z m) (ec60404_5613_1_2657 i K d B z m))

private theorem ec60404_5613_1_2911 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1801 z) ec60404_5613_1_1319 → @LT.lt Real Real.instLT (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1042 ec60404_5613_1_1319) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) ec60404_5613_1_1042 ec60404_5613_1_1319 (ec60404_5613_1_2895 i K d B z m)

private theorem ec60404_5613_1_2912 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54) (ec60404_5613_1_1752 z))) (Nat.mul (nat_lit 54) ec60404_5613_1_1020) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_1752 z) ec60404_5613_1_1020 (nat_lit 54) (ec60404_5613_1_2904 i K d B z m)

private theorem ec60404_5613_1_2913 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1025 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_1752 z) ec60404_5613_1_175 ec60404_5613_1_1025 ec60404_5613_1_922 (ec60404_5613_1_2902 i K d B z m)

private theorem ec60404_5613_1_2914 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1455 ec60404_5613_1_1604) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1455 ec60404_5613_1_1604 Bool.false Bool.false (ec60404_5613_1_2905 i K d B z m)

private theorem ec60404_5613_1_2915 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_418 (ec60404_5613_1_2324 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_418 (ec60404_5613_1_1813 z) (ec60404_5613_1_2324 i K d B z m) (ec60404_5613_1_2903 i K d B z m)

private theorem ec60404_5613_1_2916 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1813 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_418) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_418 (ec60404_5613_1_1813 z) (ec60404_5613_1_2324 i K d B z m) (ec60404_5613_1_2903 i K d B z m)

private theorem ec60404_5613_1_2917 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1813 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_418) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_418 (ec60404_5613_1_1813 z) (ec60404_5613_1_2324 i K d B z m) (ec60404_5613_1_2903 i K d B z m)

private theorem ec60404_5613_1_2918 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_417 K) (ec60404_5613_1_362 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_957 ec60404_5613_1_1204) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_417 K) (ec60404_5613_1_362 K) ec60404_5613_1_957 ec60404_5613_1_1204 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_564 (ec60404_5613_1_417 K) (ec60404_5613_1_2347 i K d B z m) (ec60404_5613_1_2622 i K d B z m)) (ec60404_5613_1_2810 i K d B z m)

private theorem ec60404_5613_1_2919 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_957 ec60404_5613_1_1204) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2918 i K d B z m (ec60404_5613_1_340 K)

private theorem ec60404_5613_1_2922 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2085 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1197 ec60404_5613_1_1148) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2085 i d z m) ec60404_5613_1_1197 ec60404_5613_1_1148 (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_807 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2482 i K d B z m) (ec60404_5613_1_2646 i K d B z m)) (ec60404_5613_1_2706 i K d B z m)

private theorem ec60404_5613_1_2924 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1796 z) ec60404_5613_1_1088 → @Eq Real (ec60404_5613_1_1796 z) (ec60404_5613_1_1807 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1040 ec60404_5613_1_1088) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_1807 z) (ec60404_5613_1_1796 z) ec60404_5613_1_1040 ec60404_5613_1_1088 (ec60404_5613_1_2912 i K d B z m)

private theorem ec60404_5613_1_2925 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1197 ec60404_5613_1_1148) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2922 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_54 i) (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2085 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2111 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2085 i d z m)) (ec60404_5613_1_2079 d z m))

private theorem ec60404_5613_1_2927 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec60404_5613_1_1393) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1393 Bool.false (nat_lit 343597383679) (ec60404_5613_1_2919 i K d B z m)

private theorem ec60404_5613_1_2928 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2028 m)) ec60404_5613_1_1258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1813 z) (ec60404_5613_1_2028 m))) (Nat.add ec60404_5613_1_1011 ec60404_5613_1_1258) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2532 i K d B z m (ec60404_5613_1_1813 z) (ec60404_5613_1_2028 m) ec60404_5613_1_1011 ec60404_5613_1_1258 (ec60404_5613_1_2916 i K d B z m)

private theorem ec60404_5613_1_2929 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_396 (ec60404_5613_1_2275 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_396 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2275 i d B z m) (ec60404_5613_1_2915 i K d B z m)

private theorem ec60404_5613_1_2930 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1964 i K d B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_396) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_396 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2275 i d B z m) (ec60404_5613_1_2915 i K d B z m)

private theorem ec60404_5613_1_2931 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_1964 i K d B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_396) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_396 (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_2275 i d B z m) (ec60404_5613_1_2915 i K d B z m)

private theorem ec60404_5613_1_2934 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1396 ec60404_5613_1_1229) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1396 ec60404_5613_1_1229 Bool.false Bool.false (ec60404_5613_1_2927 i K d B z m)

private theorem ec60404_5613_1_2935 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 900719925474099199)) ec60404_5613_1_1448) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1448 Bool.false (nat_lit 900719925474099199) (ec60404_5613_1_2925 i K d B z m)

private theorem ec60404_5613_1_2938 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1823 z) ec60404_5613_1_1060 → @LT.lt Real Real.instLT (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_1823 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1002 ec60404_5613_1_1060) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_1823 z) ec60404_5613_1_1002 ec60404_5613_1_1060 (ec60404_5613_1_2930 i K d B z m)

private theorem ec60404_5613_1_2942 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_55 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_367) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_367 (ec60404_5613_1_55 B) (ec60404_5613_1_2268 i d B z m) (ec60404_5613_1_2929 i K d B z m)

private theorem ec60404_5613_1_2943 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_367 (ec60404_5613_1_2268 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_367 (ec60404_5613_1_55 B) (ec60404_5613_1_2268 i d B z m) (ec60404_5613_1_2929 i K d B z m)

private theorem ec60404_5613_1_2944 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_55 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_367) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_367 (ec60404_5613_1_55 B) (ec60404_5613_1_2268 i d B z m) (ec60404_5613_1_2929 i K d B z m)

private theorem ec60404_5613_1_2945 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_412 i) (ec60404_5613_1_361 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_947 ec60404_5613_1_1177) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_412 i) (ec60404_5613_1_361 i) ec60404_5613_1_947 ec60404_5613_1_1177 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_547 (ec60404_5613_1_412 i) (ec60404_5613_1_2342 i K d B z m) (ec60404_5613_1_2625 i K d B z m)) (ec60404_5613_1_2823 i K d B z m)

private theorem ec60404_5613_1_2946 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_947 ec60404_5613_1_1177) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2945 i K d B z m (ec60404_5613_1_336 i)

private theorem ec60404_5613_1_2948 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1451 ec60404_5613_1_1483) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1451 ec60404_5613_1_1483 Bool.false Bool.false (ec60404_5613_1_2935 i K d B z m)

private theorem ec60404_5613_1_2950 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec60404_5613_1_1385) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1385 Bool.false (nat_lit 343597383679) (ec60404_5613_1_2946 i K d B z m)

private theorem ec60404_5613_1_2951 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) B ec60404_5613_1_971 → @Eq Real (ec60404_5613_1_55 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_993 ec60404_5613_1_971) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_55 B) B ec60404_5613_1_993 ec60404_5613_1_971 (ec60404_5613_1_2942 i K d B z m)

private theorem ec60404_5613_1_2953 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2170 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_339) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_339 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2162 i B z m) (ec60404_5613_1_2943 i K d B z m)

private theorem ec60404_5613_1_2954 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_339 (ec60404_5613_1_2162 i B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_339 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2162 i B z m) (ec60404_5613_1_2943 i K d B z m)

private theorem ec60404_5613_1_2955 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2170 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_339) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_339 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2162 i B z m) (ec60404_5613_1_2943 i K d B z m)

private theorem ec60404_5613_1_2956 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1562 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1389 ec60404_5613_1_1562) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1389 ec60404_5613_1_1562 Bool.false Bool.false (ec60404_5613_1_2950 i K d B z m)

private theorem ec60404_5613_1_2958 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1813 z) (ec60404_5613_1_2028 m))) (Nat.add ec60404_5613_1_1011 ec60404_5613_1_1258) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2928 i K d B z m (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_899 (ec60404_5613_1_2028 m) (ec60404_5613_1_2517 i K d B z m) (ec60404_5613_1_2519 i K d B z m))

private theorem ec60404_5613_1_2959 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1840 z) (ec60404_5613_1_1826 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_937 ec60404_5613_1_1202) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m (ec60404_5613_1_1840 z) (ec60404_5613_1_1826 z) ec60404_5613_1_937 ec60404_5613_1_1202 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_1823 z) ec60404_5613_1_923 (nat_lit 65536) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_520 (ec60404_5613_1_1823 z) (ec60404_5613_1_2323 i K d B z m) (ec60404_5613_1_2632 i K d B z m))) (ec60404_5613_1_2819 i K d B z m)

private theorem ec60404_5613_1_2960 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_937 ec60404_5613_1_1202) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2959 i K d B z m (ec60404_5613_1_1996 i K d B z genericMarker)

private theorem ec60404_5613_1_2963 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_299 (ec60404_5613_1_2153 i z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_299 B (ec60404_5613_1_2153 i z m) (ec60404_5613_1_2954 i K d B z m)

private theorem ec60404_5613_1_2964 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_299) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_299 B (ec60404_5613_1_2153 i z m) (ec60404_5613_1_2954 i K d B z m)

private theorem ec60404_5613_1_2965 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_299) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_299 B (ec60404_5613_1_2153 i z m) (ec60404_5613_1_2954 i K d B z m)

private theorem ec60404_5613_1_2966 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_55 B) ec60404_5613_1_987 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_55 B)) (Nat.add ec60404_5613_1_976 ec60404_5613_1_987) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_55 B) ec60404_5613_1_976 ec60404_5613_1_987 (ec60404_5613_1_2953 i K d B z m)

private theorem ec60404_5613_1_2967 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2178 i d z m) ec60404_5613_1_1457 → @Eq Real (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2178 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_980 ec60404_5613_1_1457) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2178 i d z m) ec60404_5613_1_980 ec60404_5613_1_1457 (ec60404_5613_1_2955 i K d B z m)

private theorem ec60404_5613_1_2969 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 14)) ec60404_5613_1_1388) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1388 Bool.true (nat_lit 14) (ec60404_5613_1_2960 i K d B z genericMarker m)

private theorem ec60404_5613_1_2976 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2047 z m) ec60404_5613_1_1214 → @Eq Real (ec60404_5613_1_2047 z m) (ec60404_5613_1_2078 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1433 ec60404_5613_1_1214) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_2078 z m) (ec60404_5613_1_2047 z m) ec60404_5613_1_1433 ec60404_5613_1_1214 (ec60404_5613_1_2958 i K d B z m)

private theorem ec60404_5613_1_2977 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_931 ec60404_5613_1_1181) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) ec60404_5613_1_931 ec60404_5613_1_1181 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_1802 z) ec60404_5613_1_918 (nat_lit 65536) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_505 (ec60404_5613_1_1802 z) (ec60404_5613_1_2284 i K d B z m) (ec60404_5613_1_2633 i K d B z m))) (ec60404_5613_1_2830 i K d B z m)

private theorem ec60404_5613_1_2978 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) B)) (Nat.mul (nat_lit 1048576) ec60404_5613_1_966) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m B ec60404_5613_1_966 (nat_lit 1048576) (ec60404_5613_1_2965 i K d B z m)

private theorem ec60404_5613_1_2979 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_931 ec60404_5613_1_1181) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2977 i K d B z m (ec60404_5613_1_2010 i K d B z genericMarker)

private theorem ec60404_5613_1_2980 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_242) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_242 (ec60404_5613_1_54 i) (ec60404_5613_1_2122 z m) (ec60404_5613_1_2963 i K d B z m)

private theorem ec60404_5613_1_2981 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_54 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_242) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_242 (ec60404_5613_1_54 i) (ec60404_5613_1_2122 z m) (ec60404_5613_1_2963 i K d B z m)

private theorem ec60404_5613_1_2982 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_242 (ec60404_5613_1_2122 z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_242 (ec60404_5613_1_54 i) (ec60404_5613_1_2122 z m) (ec60404_5613_1_2963 i K d B z m)

private theorem ec60404_5613_1_2983 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 2206763817411543039)) ec60404_5613_1_1381) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1381 Bool.true (nat_lit 2206763817411543039) (ec60404_5613_1_2979 i K d B z genericMarker m)

private theorem ec60404_5613_1_2987 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1964 i K d B) ec60404_5613_1_1000 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) B) (ec60404_5613_1_1964 i K d B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_982 ec60404_5613_1_1000) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2529 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) B) (ec60404_5613_1_1964 i K d B) ec60404_5613_1_982 ec60404_5613_1_1000 (ec60404_5613_1_2978 i K d B z m)

private theorem ec60404_5613_1_2988 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_54 i))) (Nat.mul (nat_lit 1048576) ec60404_5613_1_963) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_54 i) ec60404_5613_1_963 (nat_lit 1048576) (ec60404_5613_1_2980 i K d B z m)

private theorem ec60404_5613_1_2989 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_54 i) ec60404_5613_1_175) (Nat.add ec60404_5613_1_962 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2525 i K d B z m (ec60404_5613_1_54 i) ec60404_5613_1_175 ec60404_5613_1_962 ec60404_5613_1_922 (ec60404_5613_1_2981 i K d B z m)

private theorem ec60404_5613_1_2990 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_445) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_146) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_146 ec60404_5613_1_445 (ec60404_5613_1_2084 z m) (ec60404_5613_1_2982 i K d B z m)

private theorem ec60404_5613_1_2991 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_146 (ec60404_5613_1_2084 z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_146 ec60404_5613_1_445 (ec60404_5613_1_2084 z m) (ec60404_5613_1_2982 i K d B z m)

private theorem ec60404_5613_1_2992 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) ec60404_5613_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_146) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_146 ec60404_5613_1_445 (ec60404_5613_1_2084 z m) (ec60404_5613_1_2982 i K d B z m)

private theorem ec60404_5613_1_2994 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1392 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1386 ec60404_5613_1_1392) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1386 ec60404_5613_1_1392 Bool.true Bool.true (ec60404_5613_1_2983 i K d B z genericMarker m)

private theorem ec60404_5613_1_2998 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1964 i K d B) ec60404_5613_1_1000 → @LE.le Real Real.instLE (ec60404_5613_1_119 i) (ec60404_5613_1_1964 i K d B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_972 ec60404_5613_1_1000) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2529 i K d B z m (ec60404_5613_1_119 i) (ec60404_5613_1_1964 i K d B) ec60404_5613_1_972 ec60404_5613_1_1000 (ec60404_5613_1_2988 i K d B z m)

private theorem ec60404_5613_1_2999 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_5613_1_445)) (Nat.mul (nat_lit 100) ec60404_5613_1_943) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m ec60404_5613_1_445 ec60404_5613_1_943 (nat_lit 100) (ec60404_5613_1_2990 i K d B z m)

private theorem ec60404_5613_1_3000 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_5613_1_445) (Nat.mul (nat_lit 1) ec60404_5613_1_942) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2534 i K d B z m ec60404_5613_1_445 ec60404_5613_1_942 (nat_lit 1) (ec60404_5613_1_2992 i K d B z m)

private theorem ec60404_5613_1_3001 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_95 ec60404_5613_1_491 :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_95 (ec60404_5613_1_2018 z m) ec60404_5613_1_491 (ec60404_5613_1_2991 i K d B z m)

private theorem ec60404_5613_1_3002 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2018 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_95) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_95 (ec60404_5613_1_2018 z m) ec60404_5613_1_491 (ec60404_5613_1_2991 i K d B z m)

private theorem ec60404_5613_1_3003 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (ec60404_5613_1_2018 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_95) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_95 (ec60404_5613_1_2018 z m) ec60404_5613_1_491 (ec60404_5613_1_2991 i K d B z m)

private theorem ec60404_5613_1_3004 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_879 ec60404_5613_1_1257) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_879 ec60404_5613_1_1257 Bool.false Bool.false (ec60404_5613_1_2475 i K d B z m ec60404_5613_1_855 Bool.false (nat_lit 687194767359) (ec60404_5613_1_2477 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_845 (ec60404_5613_1_2478 i K d B z m) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_263 ec60404_5613_1_171 (ec60404_5613_1_2168 d z m) (ec60404_5613_1_2648 i K d B z m)) ec60404_5613_1_470)) (ec60404_5613_1_2779 i K d B z m)

private theorem ec60404_5613_1_3009 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_173 ec60404_5613_1_930 → @LT.lt Real Real.instLT ec60404_5613_1_482 ec60404_5613_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_964 ec60404_5613_1_930) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m ec60404_5613_1_482 ec60404_5613_1_173 ec60404_5613_1_964 ec60404_5613_1_930 (ec60404_5613_1_2999 i K d B z m)

private theorem ec60404_5613_1_3010 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_19 ec60404_5613_1_283 :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2523 i K d B z m ec60404_5613_1_19 ec60404_5613_1_170 ec60404_5613_1_283 (ec60404_5613_1_3001 i K d B z m)

private theorem ec60404_5613_1_3011 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) ec60404_5613_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 ec60404_5613_1_19) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m ec60404_5613_1_19 ec60404_5613_1_170 ec60404_5613_1_283 (ec60404_5613_1_3001 i K d B z m)

private theorem ec60404_5613_1_3012 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_911 ec60404_5613_1_19) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2521 i K d B z m ec60404_5613_1_19 ec60404_5613_1_170 ec60404_5613_1_283 (ec60404_5613_1_3001 i K d B z m)

private theorem ec60404_5613_1_3013 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_5613_1_2018 z m))) (Nat.mul (nat_lit 2) ec60404_5613_1_933) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_2018 z m) ec60404_5613_1_933 (nat_lit 2) (ec60404_5613_1_3002 i K d B z m)

private theorem ec60404_5613_1_3016 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_911 (nat_lit 1)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2520 i K d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400)) (ec60404_5613_1_3010 i K d B z m)

private theorem ec60404_5613_1_3018 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_684 ec60404_5613_1_1364 → @LT.lt Real Real.instLT ec60404_5613_1_170 ec60404_5613_1_684 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_929 ec60404_5613_1_1364) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m ec60404_5613_1_170 ec60404_5613_1_684 ec60404_5613_1_929 ec60404_5613_1_1364 (ec60404_5613_1_3012 i K d B z m)

private theorem ec60404_5613_1_3019 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2059 d z m) ec60404_5613_1_1224 → @LE.le Real Real.instLE (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_946 ec60404_5613_1_1224) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2529 i K d B z m (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) ec60404_5613_1_946 ec60404_5613_1_1224 (ec60404_5613_1_3013 i K d B z m)

private theorem ec60404_5613_1_3023 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_925) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_170 (nat_lit 0) ec60404_5613_1_925 (ec60404_5613_1_2531 i K d B z m) (ec60404_5613_1_3011 i K d B z m)

private theorem ec60404_5613_1_3024 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_5613_1_127) (Nat.mul (nat_lit 70) ec60404_5613_1_917) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2535 i K d B z m (nat_lit 70) (ec60404_5613_1_3016 i K d B z m)

private theorem ec60404_5613_1_3025 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_925) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3023 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_5613_1_3027 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_5613_1_127) (Nat.mul (nat_lit 1048576) ec60404_5613_1_917) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2535 i K d B z m (nat_lit 1048576) (ec60404_5613_1_3016 i K d B z m)

private theorem ec60404_5613_1_3030 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_917) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_917 (ec60404_5613_1_2531 i K d B z m) (ec60404_5613_1_3016 i K d B z m)

private theorem ec60404_5613_1_3031 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_917) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3030 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec60404_5613_1_3032 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 5802843934150220038589644799)) ec60404_5613_1_935) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_935 Bool.false (nat_lit 5802843934150220038589644799) (ec60404_5613_1_3025 i K d B z m)

private theorem ec60404_5613_1_3037 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 111809996877132163885887804841181966148697455260540107675627746495493570559)) ec60404_5613_1_924) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_924 Bool.true (nat_lit 111809996877132163885887804841181966148697455260540107675627746495493570559) (ec60404_5613_1_3031 i K d B z m)

private theorem ec60404_5613_1_3038 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_952 ec60404_5613_1_1305) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_952 ec60404_5613_1_1305 Bool.false Bool.true (ec60404_5613_1_3032 i K d B z m)

private theorem ec60404_5613_1_3040 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1295 ec60404_5613_1_1255) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2720 i K d B z m (ec60404_5613_1_2764 i K d B z m)

private theorem ec60404_5613_1_3052 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_421 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_401 d) ec60404_5613_1_175) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_847 ec60404_5613_1_1096) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2469 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_421 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_401 d) ec60404_5613_1_175) ec60404_5613_1_847 ec60404_5613_1_1096 (ec60404_5613_1_2472 i K d B z m (ec60404_5613_1_421 d) ec60404_5613_1_836 (nat_lit 65536) (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_225 (ec60404_5613_1_421 d) (ec60404_5613_1_2152 d z m) (ec60404_5613_1_2653 i K d B z m))) (ec60404_5613_1_2890 i K d B z m)

private theorem ec60404_5613_1_3053 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_847 ec60404_5613_1_1096) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3052 i K d B z m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_401 d)).2.1 (ec60404_5613_1_1696 d))

private theorem ec60404_5613_1_3054 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec60404_5613_1_1320) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1320 Bool.true (nat_lit 343597383679) (ec60404_5613_1_3053 i K d B z m)

private theorem ec60404_5613_1_3056 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1429 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1329 ec60404_5613_1_1429) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1329 ec60404_5613_1_1429 Bool.true Bool.true (ec60404_5613_1_3054 i K d B z m)

private theorem ec60404_5613_1_3062 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_486)) (Nat.add ec60404_5613_1_1104 ec60404_5613_1_1113) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2796 i K d B z m (ec60404_5613_1_2762 i K d B z m)

private theorem ec60404_5613_1_3063 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2047 z m) (ec60404_5613_1_2078 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1433 ec60404_5613_1_1214) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2976 i K d B z m (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_833 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2496 i K d B z m) (ec60404_5613_1_2635 i K d B z m))

private theorem ec60404_5613_1_3064 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1433 ec60404_5613_1_1214) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3063 i K d B z m (ec60404_5613_1_2371 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3066 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_1985 m) ec60404_5613_1_1099 → @Eq Real (ec60404_5613_1_1985 m) (ec60404_5613_1_1982 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1417 ec60404_5613_1_1099) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_1982 m) (ec60404_5613_1_1985 m) ec60404_5613_1_1417 ec60404_5613_1_1099 (ec60404_5613_1_3062 i K d B z m)

private theorem ec60404_5613_1_3067 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_946 ec60404_5613_1_1224) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3019 i K d B z m (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_854 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2502 i K d B z m) (ec60404_5613_1_2620 i K d B z m))

private theorem ec60404_5613_1_3068 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2017 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1083 ec60404_5613_1_1139) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2842 i K d B z m (ec60404_5613_1_2725 i K d B z m)

private theorem ec60404_5613_1_3070 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 88544371553805847756799)) ec60404_5613_1_1571) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1571 Bool.false (nat_lit 88544371553805847756799) (ec60404_5613_1_3064 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3071 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1083 ec60404_5613_1_1139) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3068 i K d B z m (ec60404_5613_1_2339 i K d B z m genericMarker)

private theorem ec60404_5613_1_3072 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1411 ec60404_5613_1_1478) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2906 i K d B z genericMarker m (ec60404_5613_1_2475 i K d B z m ec60404_5613_1_1473 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2074 d z m) ec60404_5613_1_967 ec60404_5613_1_1350 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_587 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2349 i K d B z m) (ec60404_5613_1_2617 i K d B z m)) (ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_1927 d z) (ec60404_5613_1_2028 m) ec60404_5613_1_985 ec60404_5613_1_1062 (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_605 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2365 i K d B z m) (ec60404_5613_1_2613 i K d B z m)) (ec60404_5613_1_2464 i K d B z m ec60404_5613_1_715 (ec60404_5613_1_2028 m) (ec60404_5613_1_2458 i K d B z m) (ec60404_5613_1_2467 i K d B z m))) (ec60404_5613_1_2106 d z m (ec60404_5613_1_2044 d z m (ec60404_5613_1_2002 i K d B z genericMarker) (ec60404_5613_1_2341 i K d B z m genericMarker_1)))))

private theorem ec60404_5613_1_3073 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_817 ec60404_5613_1_1142) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_817 ec60404_5613_1_1142 Bool.true Bool.true (ec60404_5613_1_2475 i K d B z m ec60404_5613_1_786 Bool.true (nat_lit 2667813756660157551238619484820926916198399) (ec60404_5613_1_2469 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_761 (ec60404_5613_1_2478 i K d B z m) (ec60404_5613_1_2661 i K d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec60404_5613_1_2889 i K d B z m)

private theorem ec60404_5613_1_3080 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1484 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1574 ec60404_5613_1_1484) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1574 ec60404_5613_1_1484 Bool.false Bool.true (ec60404_5613_1_3070 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3081 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 24923405216147241085766831391218073599)) ec60404_5613_1_1412) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1412 Bool.true (nat_lit 24923405216147241085766831391218073599) (ec60404_5613_1_3071 i K d B z m genericMarker)

private theorem ec60404_5613_1_3083 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_946 ec60404_5613_1_1224) Bool.false :=
  fun (i K d : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3067 i K d B z m (ec60404_5613_1_2582 i K d hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3086 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 675539944105574399)) ec60404_5613_1_1401) Bool.false :=
  fun (i K d : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1401 Bool.false (nat_lit 675539944105574399) (ec60404_5613_1_3083 i K d hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3091 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1618 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1409 ec60404_5613_1_1618) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1409 ec60404_5613_1_1618 Bool.false Bool.true (ec60404_5613_1_3086 i K d hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3092 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1446 ec60404_5613_1_1211) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2799 i K d hi B z genericMarker m genericMarker_1 (ec60404_5613_1_2826 i K d B z genericMarker m)

private theorem ec60404_5613_1_3093 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1620 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1578 ec60404_5613_1_1620) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1578 ec60404_5613_1_1620 Bool.true Bool.false (ec60404_5613_1_3092 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3098 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2085 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2091 i d z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1146 ec60404_5613_1_1450) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2719 i K d B z m (ec60404_5613_1_2907 i K d B z m)

private theorem ec60404_5613_1_3099 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1451 ec60404_5613_1_1483) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2948 i K d B z m (ec60404_5613_1_2678 i K d B z m)

private theorem ec60404_5613_1_3104 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1146 ec60404_5613_1_1450) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3098 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.gapR (ec60404_5613_1_2059 d z m) ec60404_5613_1_171 (ec60404_5613_1_54 i) (ec60404_5613_1_2083 d z m) (ec60404_5613_1_2085 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2083 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2072 d z m (ec60404_5613_1_54 i)) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_2069 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2059 d z m) (ec60404_5613_1_54 i) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2069 i d z m) (ec60404_5613_1_2352 d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_72 i (ec60404_5613_1_2034 d z m) ec60404_5613_1_127 (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2056 d z m))) (ec60404_5613_1_2404 i d z m)))

private theorem ec60404_5613_1_3105 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 900719925474099199)) ec60404_5613_1_1570) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1570 Bool.false (nat_lit 900719925474099199) (ec60404_5613_1_3104 i K d B z m)

private theorem ec60404_5613_1_3107 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) (ec60404_5613_1_1940 m))) (Nat.add ec60404_5613_1_1104 ec60404_5613_1_1050) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2798 i K d B z m (ec60404_5613_1_2874 i K d B z m)

private theorem ec60404_5613_1_3113 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (ec60404_5613_1_2001 m) ec60404_5613_1_1180 → @Eq Real (ec60404_5613_1_2001 m) (ec60404_5613_1_2039 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1387 ec60404_5613_1_1180) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2527 i K d B z m (ec60404_5613_1_2039 m) (ec60404_5613_1_2001 m) ec60404_5613_1_1387 ec60404_5613_1_1180 (ec60404_5613_1_3107 i K d B z m)

private theorem ec60404_5613_1_3114 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_1794 z) (ec60404_5613_1_1983 i K d B z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1081 ec60404_5613_1_1084) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2862 i K d B z m (ec60404_5613_1_2833 i K d B z m)

private theorem ec60404_5613_1_3115 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1081 ec60404_5613_1_1084) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3114 i K d B z m (ec60404_5613_1_1976 i K d B z)

private theorem ec60404_5613_1_3120 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 24923405216147241085766831391218073599)) ec60404_5613_1_1390) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1390 Bool.false (nat_lit 24923405216147241085766831391218073599) (ec60404_5613_1_3115 i K d B z m)

private theorem ec60404_5613_1_3129 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2018 z m) (ec60404_5613_1_2022 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1154 ec60404_5613_1_936) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2701 i K d B z m (ec60404_5613_1_3003 i K d B z m)

private theorem ec60404_5613_1_3131 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1154 ec60404_5613_1_936) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3129 i K d B z m (ec60404_5613_1_2405 z m)

private theorem ec60404_5613_1_3135 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 1351079888211148799)) ec60404_5613_1_1372) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1372 Bool.false (nat_lit 1351079888211148799) (ec60404_5613_1_3131 i K d B z m)

private theorem ec60404_5613_1_3139 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1796 z) (ec60404_5613_1_1807 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1040 ec60404_5613_1_1088) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2924 i K d B z m (ec60404_5613_1_2816 i K d B z m)

private theorem ec60404_5613_1_3140 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1040 ec60404_5613_1_1088) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3139 i K d B z m (ec60404_5613_1_1839 z)

private theorem ec60404_5613_1_3141 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1396 ec60404_5613_1_1229) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2934 i K d B z m (ec60404_5613_1_2809 i K d B z m)

private theorem ec60404_5613_1_3142 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1940 m) (ec60404_5613_1_1943 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1065 ec60404_5613_1_1049) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2864 i K d B z m (ec60404_5613_1_2873 i K d B z m)

private theorem ec60404_5613_1_3143 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1065 ec60404_5613_1_1049) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3142 i K d B z m (ec60404_5613_1_1929 m)

private theorem ec60404_5613_1_3144 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1374 ec60404_5613_1_1572) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1374 ec60404_5613_1_1572 Bool.false Bool.false (ec60404_5613_1_3135 i K d B z m)

private theorem ec60404_5613_1_3145 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 1712723364932931385343937061964873369652088012799)) ec60404_5613_1_1379) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1379 Bool.false (nat_lit 1712723364932931385343937061964873369652088012799) (ec60404_5613_1_3140 i K d B z m)

private theorem ec60404_5613_1_3146 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1813 z) (ec60404_5613_1_1814 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1088 ec60404_5613_1_1007) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2839 i K d B z m (ec60404_5613_1_2917 i K d B z m)

private theorem ec60404_5613_1_3147 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1088 ec60404_5613_1_1007) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3146 i K d B z m (ec60404_5613_1_1810 z)

private theorem ec60404_5613_1_3148 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 88544371553805847756799)) ec60404_5613_1_1370) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1370 Bool.false (nat_lit 88544371553805847756799) (ec60404_5613_1_3143 i K d B z m)

private theorem ec60404_5613_1_3149 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2022 z m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1157 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2700 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3150 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1269 ec60404_5613_1_1391) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2738 i K d B z genericMarker m (ec60404_5613_1_3004 i K d B z m)

private theorem ec60404_5613_1_3157 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1617 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1383 ec60404_5613_1_1617) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1383 ec60404_5613_1_1617 Bool.false Bool.false (ec60404_5613_1_3145 i K d B z m)

private theorem ec60404_5613_1_3159 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 88544371553805847756799)) ec60404_5613_1_1371) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1371 Bool.false (nat_lit 88544371553805847756799) (ec60404_5613_1_3147 i K d B z m)

private theorem ec60404_5613_1_3161 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1376 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1375 ec60404_5613_1_1376) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1375 ec60404_5613_1_1376 Bool.false Bool.false (ec60404_5613_1_3148 i K d B z m)

private theorem ec60404_5613_1_3166 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_486 ec60404_5613_1_481) (Nat.add ec60404_5613_1_1120 ec60404_5613_1_954) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2773 i K d B z m (ec60404_5613_1_3000 i K d B z m)

private theorem ec60404_5613_1_3173 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1975 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1124 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2756 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3179 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2178 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_980 ec60404_5613_1_1457) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2967 i K d B z m (ec60404_5613_1_2843 i K d B z m)

private theorem ec60404_5613_1_3180 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1284 ec60404_5613_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2722 i K d B z m (ec60404_5613_1_3040 i K d B z m)

private theorem ec60404_5613_1_3181 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1964 i K d B) (ec60404_5613_1_1823 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1002 ec60404_5613_1_1060) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2938 i K d B z m (ec60404_5613_1_2865 i K d B z m)

private theorem ec60404_5613_1_3182 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1002 ec60404_5613_1_1060) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3181 i K d B z m (ec60404_5613_1_2007 i K d B z genericMarker)

private theorem ec60404_5613_1_3183 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_980 ec60404_5613_1_1457) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3179 i K d B z m (ec60404_5613_1_2357 i d z m)

private theorem ec60404_5613_1_3184 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1608 ec60404_5613_1_1625) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1608 ec60404_5613_1_1625 Bool.false Bool.false (ec60404_5613_1_3180 i K d B z m)

private theorem ec60404_5613_1_3189 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 107375820799)) ec60404_5613_1_1355) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1355 Bool.true (nat_lit 107375820799) (ec60404_5613_1_3182 i K d B z genericMarker m)

private theorem ec60404_5613_1_3192 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec60404_5613_1_1557) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1557 Bool.false (nat_lit 112589990684262399) (ec60404_5613_1_3183 i K d B z m)

private theorem ec60404_5613_1_3196 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1108 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2797 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3197 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1420 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1359 ec60404_5613_1_1420) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1359 ec60404_5613_1_1420 Bool.true Bool.true (ec60404_5613_1_3189 i K d B z genericMarker m)

private theorem ec60404_5613_1_3218 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1763 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1077 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2852 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3219 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1456 ec60404_5613_1_1610) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2732 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3072 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3220 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2001 m) (ec60404_5613_1_2039 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1387 ec60404_5613_1_1180) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3113 i K d B z m (ec60404_5613_1_2520 i K d B z m ec60404_5613_1_770 (ec60404_5613_1_2001 m) (ec60404_5613_1_2459 i K d B z m) (ec60404_5613_1_2650 i K d B z m))

private theorem ec60404_5613_1_3221 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1387 ec60404_5613_1_1180) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3220 i K d B z m (ec60404_5613_1_2334 i K d B z m genericMarker)

private theorem ec60404_5613_1_3222 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1659 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1645 ec60404_5613_1_1659) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1645 ec60404_5613_1_1659 Bool.false Bool.true (ec60404_5613_1_3219 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3223 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1943 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1067 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2863 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3228 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 88544371553805847756799)) ec60404_5613_1_1552) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1552 Bool.false (nat_lit 88544371553805847756799) (ec60404_5613_1_3221 i K d B z m genericMarker)

private theorem ec60404_5613_1_3229 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_55 B)) (Nat.add ec60404_5613_1_976 ec60404_5613_1_987) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2966 i K d B z m (ec60404_5613_1_2944 i K d B z m)

private theorem ec60404_5613_1_3233 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) B) (ec60404_5613_1_1964 i K d B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_982 ec60404_5613_1_1000) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2987 i K d B z m (ec60404_5613_1_2931 i K d B z m)

private theorem ec60404_5613_1_3234 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_982 ec60404_5613_1_1000) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3233 i K d B z m (ec60404_5613_1_1970 i K d B B (ec60404_5613_1_1967 i K d B (ec60404_5613_1_2 B) (ec60404_5613_1_427 d) (ec60404_5613_1_1968 i K d B))).1

private theorem ec60404_5613_1_3238 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_55 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_993 ec60404_5613_1_971) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2951 i K d B z m (ec60404_5613_1_2964 i K d B z m)

private theorem ec60404_5613_1_3239 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_993 ec60404_5613_1_971) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3238 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2

private theorem ec60404_5613_1_3240 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2088 z m) (ec60404_5613_1_2062 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1220 ec60404_5613_1_1366) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (ec60404_5613_1_2088 z m) (ec60404_5613_1_2062 z m) ec60404_5613_1_1220 ec60404_5613_1_1366 (ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_2047 z m) ec60404_5613_1_1212 (nat_lit 65536) (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_833 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2496 i K d B z m) (ec60404_5613_1_2635 i K d B z m))) (ec60404_5613_1_3149 i K d B z m)

private theorem ec60404_5613_1_3241 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_119 i) (ec60404_5613_1_1964 i K d B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_972 ec60404_5613_1_1000) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2998 i K d B z m (ec60404_5613_1_2931 i K d B z m)

private theorem ec60404_5613_1_3242 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_972 ec60404_5613_1_1000) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3241 i K d B z m (ec60404_5613_1_1969 i K d B)

private theorem ec60404_5613_1_3243 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec60404_5613_1_1338) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1338 Bool.false (nat_lit 107374182399) (ec60404_5613_1_3234 i K d B z m)

private theorem ec60404_5613_1_3244 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1220 ec60404_5613_1_1366) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3240 i K d B z m (ec60404_5613_1_2276 z m)

private theorem ec60404_5613_1_3245 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec60404_5613_1_1326) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1326 Bool.false (nat_lit 112589990684262399) (ec60404_5613_1_3239 i K d B z m)

private theorem ec60404_5613_1_3246 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1985 m) (ec60404_5613_1_1982 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1417 ec60404_5613_1_1099) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3066 i K d B z m (ec60404_5613_1_2801 i K d B z m)

private theorem ec60404_5613_1_3247 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1417 ec60404_5613_1_1099) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3246 i K d B z m (ec60404_5613_1_2322 i K d B z m genericMarker)

private theorem ec60404_5613_1_3250 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1802 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1041 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2896 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3256 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 1638399)) ec60404_5613_1_1331) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1331 Bool.false (nat_lit 1638399) (ec60404_5613_1_3242 i K d B z m)

private theorem ec60404_5613_1_3257 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_940 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1347 ec60404_5613_1_940) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1347 ec60404_5613_1_940 Bool.false Bool.true (ec60404_5613_1_3243 i K d B z m)

private theorem ec60404_5613_1_3258 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1249 ec60404_5613_1_1333) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2803 i K d B z m (ec60404_5613_1_3073 i K d B z m)

private theorem ec60404_5613_1_3259 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 1351079888211148799)) ec60404_5613_1_1547) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1547 Bool.true (nat_lit 1351079888211148799) (ec60404_5613_1_3244 i K d B z m)

private theorem ec60404_5613_1_3260 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 5802843934150220038589644799)) ec60404_5613_1_1548) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1548 Bool.false (nat_lit 5802843934150220038589644799) (ec60404_5613_1_3247 i K d B z m genericMarker)

private theorem ec60404_5613_1_3262 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1565 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1529 ec60404_5613_1_1565) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1529 ec60404_5613_1_1565 Bool.true Bool.true (ec60404_5613_1_3258 i K d B z m)

private theorem ec60404_5613_1_3263 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1025 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2913 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3264 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1340 ec60404_5613_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1340 ec60404_5613_1_1395 Bool.false Bool.false (ec60404_5613_1_3256 i K d B z m)

private theorem ec60404_5613_1_3265 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1597 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1551 ec60404_5613_1_1597) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1551 ec60404_5613_1_1597 Bool.true Bool.false (ec60404_5613_1_3259 i K d B z m)

private theorem ec60404_5613_1_3266 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1635 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1550 ec60404_5613_1_1635) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1550 ec60404_5613_1_1635 Bool.false Bool.true (ec60404_5613_1_3260 i K d B z m genericMarker)

private theorem ec60404_5613_1_3270 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1386 ec60404_5613_1_1392) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2994 i K d B z genericMarker m (ec60404_5613_1_2969 i K d B z genericMarker m)

private theorem ec60404_5613_1_3272 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2184 i d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1250 ec60404_5613_1_1334) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2526 i K d B z m (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2184 i d B z m) ec60404_5613_1_1250 ec60404_5613_1_1334 (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_893 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2512 i K d B z m) (ec60404_5613_1_2588 i K d B z m)) (ec60404_5613_1_3229 i K d B z m)

private theorem ec60404_5613_1_3277 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1250 ec60404_5613_1_1334) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3272 i K d B z m (ec60404_5613_1_2388 i d B z m)

private theorem ec60404_5613_1_3279 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec60404_5613_1_1531) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1531 Bool.false (nat_lit 112589990684262399) (ec60404_5613_1_3277 i K d B z m)

private theorem ec60404_5613_1_3281 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1329 ec60404_5613_1_1429) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3056 i K d B z m (ec60404_5613_1_2871 i K d hi B z m)

private theorem ec60404_5613_1_3286 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1637 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1533 ec60404_5613_1_1637) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1533 ec60404_5613_1_1637 Bool.false Bool.true (ec60404_5613_1_3279 i K d B z m)

private theorem ec60404_5613_1_3295 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2522 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_54 i) ec60404_5613_1_175) (Nat.add ec60404_5613_1_962 ec60404_5613_1_922) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2989 i K d B z m (ec60404_5613_1_3027 i K d B z m)

private theorem ec60404_5613_1_3303 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_5613_1_482 ec60404_5613_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_964 ec60404_5613_1_930) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3009 i K d B z m (ec60404_5613_1_3024 i K d B z m)

private theorem ec60404_5613_1_3304 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_964 ec60404_5613_1_930) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3303 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_5613_1_3310 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 58028439342628100292739071)) ec60404_5613_1_1301) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1301 Bool.true (nat_lit 58028439342628100292739071) (ec60404_5613_1_3304 i K d B z m)

private theorem ec60404_5613_1_3323 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2063 m) (ec60404_5613_1_2021 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1145 ec60404_5613_1_1357) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2749 i K d B z m (ec60404_5613_1_3173 i K d B z m)

private theorem ec60404_5613_1_3324 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1145 ec60404_5613_1_1357) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3323 i K d B z m (ec60404_5613_1_2358 i K d B z m genericMarker)

private theorem ec60404_5613_1_3325 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 380300982912402970669049551257599)) ec60404_5613_1_1524) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1524 Bool.true (nat_lit 380300982912402970669049551257599) (ec60404_5613_1_3324 i K d B z m genericMarker)

private theorem ec60404_5613_1_3326 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_125 i)) (ec60404_5613_1_84 i ec60404_5613_1_175) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1241 ec60404_5613_1_1300) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2530 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_125 i)) (ec60404_5613_1_84 i ec60404_5613_1_175) ec60404_5613_1_1241 ec60404_5613_1_1300 (ec60404_5613_1_2524 i K d B z m (ec60404_5613_1_125 i) ec60404_5613_1_1234 (nat_lit 65536) (ec60404_5613_1_2521 i K d B z m ec60404_5613_1_865 (ec60404_5613_1_125 i) (ec60404_5613_1_2504 i K d B z m) (ec60404_5613_1_2608 i K d B z m))) (ec60404_5613_1_3295 i K d B z m)

private theorem ec60404_5613_1_3327 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1241 ec60404_5613_1_1300) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3326 i K d B z m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_54 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1)

private theorem ec60404_5613_1_3329 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1560 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1526 ec60404_5613_1_1560) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1526 ec60404_5613_1_1560 Bool.true Bool.false (ec60404_5613_1_3325 i K d B z m genericMarker)

private theorem ec60404_5613_1_3330 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 1717986918399)) ec60404_5613_1_1509) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1509 Bool.true (nat_lit 1717986918399) (ec60404_5613_1_3327 i K d B z m)

private theorem ec60404_5613_1_3331 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1502 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1513 ec60404_5613_1_1502) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1513 ec60404_5613_1_1502 Bool.true Bool.true (ec60404_5613_1_3330 i K d B z m)

private theorem ec60404_5613_1_3332 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2020 m) (ec60404_5613_1_1981 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1133 ec60404_5613_1_1351) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2769 i K d B z m (ec60404_5613_1_3196 i K d B z m)

private theorem ec60404_5613_1_3333 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1133 ec60404_5613_1_1351) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3332 i K d B z m (ec60404_5613_1_2340 i K d B z m genericMarker)

private theorem ec60404_5613_1_3334 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 5802932478521773844437401599)) ec60404_5613_1_1516) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1516 Bool.true (nat_lit 5802932478521773844437401599) (ec60404_5613_1_3333 i K d B z m genericMarker)

private theorem ec60404_5613_1_3338 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1482 ec60404_5613_1_1336) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2698 i K d B z m (ec60404_5613_1_3245 i K d B z m)

private theorem ec60404_5613_1_3339 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1551 ec60404_5613_1_1597) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3265 i K d B z m (ec60404_5613_1_2680 i K d hi B z m)

private theorem ec60404_5613_1_3342 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1665 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1650 ec60404_5613_1_1665) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1650 ec60404_5613_1_1665 Bool.true Bool.true (ec60404_5613_1_3339 i K d hi B z m)

private theorem ec60404_5613_1_3350 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1389 ec60404_5613_1_1562) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2956 i K d B z m (ec60404_5613_1_3141 i K d B z m)

private theorem ec60404_5613_1_3353 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2027 m) (ec60404_5613_1_1990 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1106 ec60404_5613_1_1345) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2822 i K d B z m (ec60404_5613_1_3223 i K d B z m)

private theorem ec60404_5613_1_3354 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1829 z) (ec60404_5613_1_1800 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1094 ec60404_5613_1_1349) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2840 i K d B z m (ec60404_5613_1_3218 i K d B z m)

private theorem ec60404_5613_1_3355 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1094 ec60404_5613_1_1349) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3354 i K d B z m (ec60404_5613_1_1862 z)

private theorem ec60404_5613_1_3356 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1106 ec60404_5613_1_1345) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3353 i K d B z m (ec60404_5613_1_2151 m)

private theorem ec60404_5613_1_3358 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 26134084547926809468749040992877882743193599)) ec60404_5613_1_1499) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1499 Bool.true (nat_lit 26134084547926809468749040992877882743193599) (ec60404_5613_1_3355 i K d B z m)

private theorem ec60404_5613_1_3359 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 88544371553805847756799)) ec60404_5613_1_1498) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1498 Bool.true (nat_lit 88544371553805847756799) (ec60404_5613_1_3356 i K d B z m)

private theorem ec60404_5613_1_3363 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1505 ec60404_5613_1_1554) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1505 ec60404_5613_1_1554 Bool.true Bool.false (ec60404_5613_1_3359 i K d B z m)

private theorem ec60404_5613_1_3372 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1436 ec60404_5613_1_1594) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2848 i K d hk B z m (ec60404_5613_1_3270 i K d B z genericMarker m)

private theorem ec60404_5613_1_3374 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_5613_1_170 ec60404_5613_1_684 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_929 ec60404_5613_1_1364) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3018 i K d B z m (ec60404_5613_1_3166 i K d B z m)

private theorem ec60404_5613_1_3375 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_929 ec60404_5613_1_1364) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3374 i K d B z m ec60404_5613_1_1683

private theorem ec60404_5613_1_3376 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 5802843934150220038589644799)) ec60404_5613_1_1477) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1477 Bool.true (nat_lit 5802843934150220038589644799) (ec60404_5613_1_3375 i K d B z m)

private theorem ec60404_5613_1_3380 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1840 z) (ec60404_5613_1_1826 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1066 ec60404_5613_1_1327) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2885 i K d B z m (ec60404_5613_1_3250 i K d B z m)

private theorem ec60404_5613_1_3381 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1066 ec60404_5613_1_1327) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3380 i K d B z m (ec60404_5613_1_1996 i K d B z genericMarker)

private theorem ec60404_5613_1_3382 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 1638424)) ec60404_5613_1_1480) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1480 Bool.true (nat_lit 1638424) (ec60404_5613_1_3381 i K d B z genericMarker m)

private theorem ec60404_5613_1_3389 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1189 ec60404_5613_1_1588) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2850 i K d B z m (ec60404_5613_1_3281 i K d hi B z m)

private theorem ec60404_5613_1_3390 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1639 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1622 ec60404_5613_1_1639) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1622 ec60404_5613_1_1639 Bool.true Bool.true (ec60404_5613_1_3389 i K d hi B z m)

private theorem ec60404_5613_1_3391 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1519 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1487 ec60404_5613_1_1519) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1487 ec60404_5613_1_1519 Bool.true Bool.true (ec60404_5613_1_3382 i K d B z genericMarker m)

private theorem ec60404_5613_1_3393 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1042 ec60404_5613_1_1319) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2911 i K d B z m (ec60404_5613_1_3263 i K d B z m)

private theorem ec60404_5613_1_3394 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1042 ec60404_5613_1_1319) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3393 i K d B z m (ec60404_5613_1_2010 i K d B z genericMarker)

private theorem ec60404_5613_1_3395 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.mul (Nat.succ (nat_lit 92487061706378294808572601346103161961212752691199)) ec60404_5613_1_1471) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1471 Bool.true (nat_lit 92487061706378294808572601346103161961212752691199) (ec60404_5613_1_3394 i K d B z genericMarker m)

private theorem ec60404_5613_1_3396 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1630 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1474 ec60404_5613_1_1630) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1474 ec60404_5613_1_1630 Bool.true Bool.true (ec60404_5613_1_3395 i K d B z genericMarker m)

private theorem ec60404_5613_1_3397 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1383 ec60404_5613_1_1617) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3157 i K d B z m (ec60404_5613_1_3099 i K d B z m)

private theorem ec60404_5613_1_3398 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1374 ec60404_5613_1_1572) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3144 i K d B z m (ec60404_5613_1_3105 i K d B z m)

private theorem ec60404_5613_1_3399 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1359 ec60404_5613_1_1420) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3197 i K d B z genericMarker m (ec60404_5613_1_3081 i K d B z m genericMarker_1)

private theorem ec60404_5613_1_3400 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1628 ec60404_5613_1_1615) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1628 ec60404_5613_1_1615 Bool.false Bool.false (ec60404_5613_1_3398 i K d B z m)

private theorem ec60404_5613_1_3401 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1592 ec60404_5613_1_1642) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1592 ec60404_5613_1_1642 Bool.true Bool.false (ec60404_5613_1_3399 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3402 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1347 ec60404_5613_1_940) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3257 i K d B z m (ec60404_5613_1_3037 i K d B z m)

private theorem ec60404_5613_1_3403 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1443 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1459 ec60404_5613_1_1443) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1459 ec60404_5613_1_1443 Bool.true Bool.true (ec60404_5613_1_3402 i K d B z m)

private theorem ec60404_5613_1_3411 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1375 ec60404_5613_1_1376) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3161 i K d B z m (ec60404_5613_1_3159 i K d B z m)

private theorem ec60404_5613_1_3412 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1587 ec60404_5613_1_1644) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1587 ec60404_5613_1_1644 Bool.false Bool.false (ec60404_5613_1_3411 i K d B z m)

private theorem ec60404_5613_1_3414 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_952 ec60404_5613_1_1305) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3038 i K d B z m (ec60404_5613_1_3310 i K d B z m)

private theorem ec60404_5613_1_3416 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1455 ec60404_5613_1_1604) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2914 i K d B z m (ec60404_5613_1_3338 i K d B z m)

private theorem ec60404_5613_1_3423 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1340 ec60404_5613_1_1395) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3264 i K d B z m (ec60404_5613_1_3120 i K d B z m)

private theorem ec60404_5613_1_3429 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1529 ec60404_5613_1_1565) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3262 i K d B z m (ec60404_5613_1_3150 i K d B z genericMarker m)

private theorem ec60404_5613_1_3430 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1667 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1641 ec60404_5613_1_1667) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1641 ec60404_5613_1_1667 Bool.true Bool.false (ec60404_5613_1_3429 i K d B z genericMarker m)

private theorem ec60404_5613_1_3454 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1194 ec60404_5613_1_1583) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2703 i K d B z m (ec60404_5613_1_3423 i K d B z m)

private theorem ec60404_5613_1_3459 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1574 ec60404_5613_1_1484) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3080 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3376 i K d B z m)

private theorem ec60404_5613_1_3462 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1526 ec60404_5613_1_1560) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3329 i K d B z m genericMarker (ec60404_5613_1_3192 i K d B z m)

private theorem ec60404_5613_1_3465 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1664 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1640 ec60404_5613_1_1664) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1640 ec60404_5613_1_1664 Bool.true Bool.true (ec60404_5613_1_3462 i K d B z m genericMarker)

private theorem ec60404_5613_1_3480 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1608 ec60404_5613_1_1625) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3184 i K d B z m (ec60404_5613_1_3350 i K d B z m)

private theorem ec60404_5613_1_3490 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1505 ec60404_5613_1_1554) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3363 i K d B z m (ec60404_5613_1_3228 i K d B z m genericMarker)

private theorem ec60404_5613_1_3497 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1513 ec60404_5613_1_1502) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3331 i K d B z m (ec60404_5613_1_3358 i K d B z m)

private theorem ec60404_5613_1_3498 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1657 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1632 ec60404_5613_1_1657) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1632 ec60404_5613_1_1657 Bool.true Bool.true (ec60404_5613_1_3497 i K d B z m)

private theorem ec60404_5613_1_3500 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1487 ec60404_5613_1_1519) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3391 i K d B z genericMarker m (ec60404_5613_1_3334 i K d B z m genericMarker_1)

private theorem ec60404_5613_1_3508 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1622 ec60404_5613_1_1639) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3390 i K d hi B z m (ec60404_5613_1_3372 i K d hk B z genericMarker m)

private theorem ec60404_5613_1_3509 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1688 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1678 ec60404_5613_1_1688) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1678 ec60404_5613_1_1688 Bool.true Bool.true (ec60404_5613_1_3508 i K d hi hk B z genericMarker m)

private theorem ec60404_5613_1_3526 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1533 ec60404_5613_1_1637) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3286 i K d B z m (ec60404_5613_1_3459 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3528 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1587 ec60404_5613_1_1644) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3412 i K d B z m (ec60404_5613_1_3397 i K d B z m)

private theorem ec60404_5613_1_3529 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1671 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1676 ec60404_5613_1_1671) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1676 ec60404_5613_1_1671 Bool.false Bool.false (ec60404_5613_1_3528 i K d B z m)

private theorem ec60404_5613_1_3530 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1459 ec60404_5613_1_1443) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3403 i K d B z m (ec60404_5613_1_3414 i K d B z m)

private theorem ec60404_5613_1_3531 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1592 ec60404_5613_1_1642) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3401 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3416 i K d B z m)

private theorem ec60404_5613_1_3532 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1674 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1612 ec60404_5613_1_1674) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1612 ec60404_5613_1_1674 Bool.true Bool.true (ec60404_5613_1_3530 i K d B z m)

private theorem ec60404_5613_1_3534 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1550 ec60404_5613_1_1635) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3266 i K d B z m genericMarker (ec60404_5613_1_3490 i K d B z m genericMarker)

private theorem ec60404_5613_1_3544 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1628 ec60404_5613_1_1615) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3400 i K d B z m (ec60404_5613_1_3454 i K d B z m)

private theorem ec60404_5613_1_3552 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1641 ec60404_5613_1_1667) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3430 i K d B z genericMarker m (ec60404_5613_1_3480 i K d B z m)

private theorem ec60404_5613_1_3553 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) ec60404_5613_1_1707 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.add ec60404_5613_1_1689 ec60404_5613_1_1707) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1689 ec60404_5613_1_1707 Bool.true Bool.true (ec60404_5613_1_3552 i K d B z genericMarker m)

private theorem ec60404_5613_1_3555 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1474 ec60404_5613_1_1630) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3396 i K d B z genericMarker m (ec60404_5613_1_3500 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3560 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1650 ec60404_5613_1_1665) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3342 i K d hi B z m (ec60404_5613_1_3526 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3562 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1680 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1692 ec60404_5613_1_1680) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1692 ec60404_5613_1_1680 Bool.true Bool.true (ec60404_5613_1_3560 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3602 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1640 ec60404_5613_1_1664) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3465 i K d B z m genericMarker (ec60404_5613_1_3534 i K d B z m genericMarker)

private theorem ec60404_5613_1_3606 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1612 ec60404_5613_1_1674) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3532 i K d B z m (ec60404_5613_1_3531 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3607 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1697 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1685 ec60404_5613_1_1697) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1685 ec60404_5613_1_1697 Bool.true Bool.false (ec60404_5613_1_3606 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3608 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1632 ec60404_5613_1_1657) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3498 i K d B z m (ec60404_5613_1_3555 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3609 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1686 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1682 ec60404_5613_1_1686) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1682 ec60404_5613_1_1686 Bool.true Bool.true (ec60404_5613_1_3608 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3610 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1676 ec60404_5613_1_1671) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3529 i K d B z m (ec60404_5613_1_3544 i K d B z m)

private theorem ec60404_5613_1_3621 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1682 ec60404_5613_1_1686) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3609 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3602 i K d B z m genericMarker_1)

private theorem ec60404_5613_1_3622 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1709 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1711 ec60404_5613_1_1709) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1711 ec60404_5613_1_1709 Bool.true Bool.true (ec60404_5613_1_3621 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3623 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1685 ec60404_5613_1_1697) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3607 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3610 i K d B z m)

private theorem ec60404_5613_1_3624 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) ec60404_5613_1_1717 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2522 i K d B z m) (Nat.add ec60404_5613_1_1713 ec60404_5613_1_1717) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2528 i K d B z m ec60404_5613_1_1713 ec60404_5613_1_1717 Bool.true Bool.true (ec60404_5613_1_3623 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3634 :
    ∀ (i K d : Nat) (B : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2465 i K d B z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2475 i K d B z m

private theorem ec60404_5613_1_3635 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LT.lt Real Real.instLT (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2203 i d B z m) → @LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2203 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_417 K)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_417 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2203 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_417 K)))))))))))))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2224 i K d B z m

private theorem ec60404_5613_1_3637 :
    ∀ (i d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2203 i d B z m) :=
  fun (i d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2603 i d hi B z m

private theorem ec60404_5613_1_3638 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10671255026640630214788821317000108858408960) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10671255026640630214788821317000108858408960) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10671255026640630214788821317000108858408960) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10671255026640630214788821317000108858408960) ec60404_5613_1_721 (ec60404_5613_1_2462 i K d B z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_721 d_1) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2464 i K d B z m

private theorem ec60404_5613_1_3639 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_2015 z m) (ec60404_5613_1_2229 i K d B z m) → False :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_2015 z m) (ec60404_5613_1_2229 i K d B z m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 447239987508528655955715486945534182823079754614940191009796294907749990400) ec60404_5613_1_911 (ec60404_5613_1_2518 i K d B z m) ec60404_5613_1_1719 (ec60404_5613_1_3624 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3622 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3562 i K d hi B z genericMarker m genericMarker_1 (ec60404_5613_1_3488_q847 i K d hi B hb z genericMarker m genericMarker_1 (ec60404_5613_1_3091 i K d hd B z genericMarker m genericMarker_1 (ec60404_5613_1_2813 i K d hi B z genericMarker m genericMarker_1 (ec60404_5613_1_2533 i K d B z m ec60404_5613_1_1460 Bool.true (nat_lit 112589990684262399) (ec60404_5613_1_2861 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_5613_1_3633 i d B z m) (ec60404_5613_1_3631 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_3633 i d B z m) (ec60404_5613_1_3631 i d z m)) (ec60404_5613_1_3632 i d B z m) (ec60404_5613_1_2137 i d z m) (ec60404_5613_1_81 (nat_lit 3) (ec60404_5613_1_3633 i d B z m) (ec60404_5613_1_2091 i d z m) (ec60404_5613_1_3637 i d hi B z m)) (ec60404_5613_1_2790 i K d B z m (ec60404_5613_1_3553 i K d B z genericMarker m (ec60404_5613_1_3509 i K d hi hk B z genericMarker m (ec60404_5613_1_3222 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3093 i K d hi B z genericMarker m genericMarker_1 (ec60404_5613_1_2474 i K d B z m ec60404_5613_1_1495 ec60404_5613_1_1447 Bool.false Bool.false (ec60404_5613_1_3634 i K d B z m ec60404_5613_1_1492 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2473 i K d B z m (ec60404_5613_1_3636 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_3632 i d B z m) (ec60404_5613_1_449 K)) ec60404_5613_1_1036 ec60404_5613_1_1352 (ec60404_5613_1_2466 i K d B z m ec60404_5613_1_690 (ec60404_5613_1_3636 i K d B z m) (ec60404_5613_1_2430 i K d B z m) (ec60404_5613_1_2587 i K d B z m)) (ec60404_5613_1_2471 i K d B z m (ec60404_5613_1_3632 i d B z m) (ec60404_5613_1_449 K) ec60404_5613_1_997 ec60404_5613_1_1048 (ec60404_5613_1_3638 i K d B z m ec60404_5613_1_630 (ec60404_5613_1_3632 i d B z m) (ec60404_5613_1_2379 i K d B z m) (ec60404_5613_1_2602 i K d B z m)) (ec60404_5613_1_3638 i K d B z m ec60404_5613_1_702 (ec60404_5613_1_449 K) (ec60404_5613_1_2457 i K d B z m) (ec60404_5613_1_2581 i K d B z m))) ((ec60404_5613_1_3635 i K d B z m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_5613_1_3635 i K d B z m).1 (ec60404_5613_1_3637 i d hi B z m) (ec60404_5613_1_1918 K hk))))) (ec60404_5613_1_3634 i K d B z m ec60404_5613_1_1444 Bool.false (nat_lit 22517998136852479) (ec60404_5613_1_2786 i K d B z m (ec60404_5613_1_2053 z m (ec60404_5613_1_2220 i K d B z m) (ec60404_5613_1_2360 i K d B z genericMarker m genericMarker_1) h))))))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec60404_5613_1_3640_q847_oai :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → (@LT.lt Real Real.instLT (ec60404_5613_1_2229 i K d B z m) (ec60404_5613_1_2015 z m) → False) → False :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec60404_5613_1_2015 z m) (ec60404_5613_1_2229 i K d B z m) (ec60404_5613_1_3639 i K d hi hk hd B hb z genericMarker m genericMarker_1)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3640_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3640_q847_oai
