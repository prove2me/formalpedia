-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3709_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:34:45.977503+00:00
-- url     : https://prove2.me/submissions/ccc2d479-6327-4829-beea-2c4919ce6417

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
import Theorems.hex_33.hex_e8.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_5613_1_3640_q847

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
theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl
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

-- Plain comparisons, including negated comparisons (for goals)
theorem realNLe (a b : ℝ) (h : ¬a ≤ b) : b < a := lt_of_not_ge h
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

end

theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h
theorem liftLt (b : Bool) (x y : ℝ) (h : x < y) (p : 0 < x) : Rules.L b x < Rules.L b y :=
  Rules.compareLt b false false 0 0 x y p h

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

private theorem ec60404_5613_1_57 :
    ∀ (K : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) c) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_52 K)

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

private theorem ec60404_5613_1_90 :
    ∀ (K : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_52 K) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) y) c :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_52 K)

private theorem ec60404_5613_1_97 :
    ∀ (i : Nat), @Eq Real (ec60404_5613_1_54 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_98 :
    ∀ (K : Nat), @Eq Real (ec60404_5613_1_52 K) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_52 K)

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

private theorem ec60404_5613_1_293 :
    ∀ (K : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) c) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_52 K) ec60404_5613_1_127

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

private theorem ec60404_5613_1_767 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) d t :=
  fun (K : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_697 K)

private theorem ec60404_5613_1_773 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  fun (K : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_697 K)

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

private theorem ec60404_5613_1_795 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) ec60404_5613_1_150 (ec60404_5613_1_697 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_697 K)

private theorem ec60404_5613_1_796 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  fun (K : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_697 K)

private theorem ec60404_5613_1_798 :
    ∀ (K : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_779 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_779 K)

private theorem ec60404_5613_1_800 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_783 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_783 i)

private theorem ec60404_5613_1_802 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_783 i)

private theorem ec60404_5613_1_803 :
    ∀ (K k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_779 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_779 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_779 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_779 K)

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

private theorem ec60404_5613_1_1275 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) ec60404_5613_1_63 (ec60404_5613_1_612 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_767 K ec60404_5613_1_63 (ec60404_5613_1_52 K) (ec60404_5613_1_612 K) (ec60404_5613_1_795 K)

private theorem ec60404_5613_1_1277 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) ec60404_5613_1_63 (ec60404_5613_1_454 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_775 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)

private theorem ec60404_5613_1_1312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_5613_1_76 ec60404_5613_1_604) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_76 (nat_lit 1)) :=
  ec60404_5613_1_650 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_5613_1_1138

private theorem ec60404_5613_1_1339 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) ec60404_5613_1_15 ec60404_5613_1_309 :=
  fun (d : Nat) ↦ ec60404_5613_1_664 d ec60404_5613_1_15 ec60404_5613_1_171 ec60404_5613_1_309 (ec60404_5613_1_1130 d)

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

private theorem ec60404_5613_1_1435 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) ec60404_5613_1_15 (ec60404_5613_1_492 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_767 K ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_492 K) (ec60404_5613_1_1275 K)

private theorem ec60404_5613_1_1449 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_941 i K d B) ec60404_5613_1_34 ec60404_5613_1_269 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_138 (ec60404_5613_1_941 i K d B) ec60404_5613_1_34 (ec60404_5613_1_862 i K d B) ec60404_5613_1_269 (ec60404_5613_1_983 i K d B)

private theorem ec60404_5613_1_1504 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (ec60404_5613_1_526 i) (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_873 i K d B ec60404_5613_1_179 (ec60404_5613_1_526 i) (ec60404_5613_1_1362 i K d B)

private theorem ec60404_5613_1_1538 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_85 ec60404_5613_1_583 :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1121 i K d B ec60404_5613_1_85 (ec60404_5613_1_862 i K d B) ec60404_5613_1_583 (ec60404_5613_1_1116 i K d B)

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

private theorem ec60404_5613_1_1699 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_203 (ec60404_5613_1_695 i) ec60404_5613_1_841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) (nat_lit 0) ec60404_5613_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_783 i)) (ec60404_5613_1_780 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_802 i ec60404_5613_1_258 ec60404_5613_1_711 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_783 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_800 i) (ec60404_5613_1_782 i (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1416 i)) ec60404_5613_1_566) (ec60404_5613_1_802 i ec60404_5613_1_366 ec60404_5613_1_597 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_783 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_412 i) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_800 i) (ec60404_5613_1_782 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)) (ec60404_5613_1_451 i hi)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_783 i) (ec60404_5613_1_412 i) (ec60404_5613_1_361 i) ec60404_5613_1_338 ec60404_5613_1_442 (ec60404_5613_1_780 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_783 i) (ec60404_5613_1_54 i) ec60404_5613_1_187 ec60404_5613_1_308 ec60404_5613_1_204 (ec60404_5613_1_782 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)) (ec60404_5613_1_780 i (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1416 i))) (ec60404_5613_1_336 i))))

private theorem ec60404_5613_1_1700 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).2 (ec60404_5613_1_1699 i hi)

private theorem ec60404_5613_1_1701 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec60404_5613_1_127 (ec60404_5613_1_54 i) (ec60404_5613_1_1700 i hi) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec60404_5613_1_1702 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_203 (ec60404_5613_1_697 K) ec60404_5613_1_818 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) (nat_lit 0) ec60404_5613_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_779 K)) (ec60404_5613_1_773 K ec60404_5613_1_63 (ec60404_5613_1_52 K) (ec60404_5613_1_612 K) (ec60404_5613_1_795 K)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_803 K ec60404_5613_1_345 ec60404_5613_1_687 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_779 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_308 (ec60404_5613_1_798 K) (ec60404_5613_1_796 K ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_492 K) (ec60404_5613_1_1275 K)) ec60404_5613_1_566) (ec60404_5613_1_803 K ec60404_5613_1_258 ec60404_5613_1_599 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_779 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_417 K) (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_798 K) (ec60404_5613_1_796 K (nat_lit 1) (ec60404_5613_1_417 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1435 K)) (ec60404_5613_1_452 K hk)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_779 K) (ec60404_5613_1_417 K) (ec60404_5613_1_362 K) ec60404_5613_1_204 ec60404_5613_1_502 (ec60404_5613_1_773 K (nat_lit 1) (ec60404_5613_1_417 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1435 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_779 K) (ec60404_5613_1_52 K) ec60404_5613_1_187 ec60404_5613_1_332 ec60404_5613_1_281 (ec60404_5613_1_796 K ec60404_5613_1_63 (ec60404_5613_1_52 K) (ec60404_5613_1_612 K) (ec60404_5613_1_795 K)) (ec60404_5613_1_773 K ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_492 K) (ec60404_5613_1_1275 K))) (ec60404_5613_1_340 K))))

private theorem ec60404_5613_1_1704 :
    ∀ (i K d : Nat) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_155 (ec60404_5613_1_941 i K d B) ec60404_5613_1_560 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) (nat_lit 0) ec60404_5613_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_978 i K d B)) (ec60404_5613_1_981 i K d B ec60404_5613_1_34 (ec60404_5613_1_862 i K d B) ec60404_5613_1_269 (ec60404_5613_1_983 i K d B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_978 i K d B) ec60404_5613_1_322 ec60404_5613_1_416 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_978 i K d B) ec60404_5613_1_210 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_978 i K d B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_978 i K d B)) (ec60404_5613_1_984 i K d B (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1449 i K d B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_978 i K d B) ec60404_5613_1_175 (ec60404_5613_1_862 i K d B) ec60404_5613_1_214 ec60404_5613_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_978 i K d B) ec60404_5613_1_127 ec60404_5613_1_158 (nat_lit 1048576) (ec60404_5613_1_981 i K d B (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1449 i K d B))) (ec60404_5613_1_984 i K d B ec60404_5613_1_34 (ec60404_5613_1_862 i K d B) ec60404_5613_1_269 (ec60404_5613_1_983 i K d B)) (ec60404_5613_1_876 i K d B ec60404_5613_1_127 (ec60404_5613_1_872 i K d B ec60404_5613_1_179 (ec60404_5613_1_526 i) (ec60404_5613_1_1362 i K d B))).1))

private theorem ec60404_5613_1_1705 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_862 i K d B) (ec60404_5613_1_1704 i K d B)

private theorem ec60404_5613_1_1721 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1699 i hi

private theorem ec60404_5613_1_1724 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1701 i hi

private theorem ec60404_5613_1_1725 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1700 i hi

private theorem ec60404_5613_1_1729 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_1702 K hk

private theorem ec60404_5613_1_1736 :
    ∀ (z n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec60404_5613_1_41 z)

private theorem ec60404_5613_1_1770 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_5613_1_39 (ec60404_5613_1_73 (ec60404_5613_1_60 (ec60404_5613_1_989 i K d) (ec60404_5613_1_1018 i K d)) (ec60404_5613_1_60 (ec60404_5613_1_904 i K d B) (ec60404_5613_1_932 i K d B))) z :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ genericMarker.1.2.1.1.1.1.1

private theorem ec60404_5613_1_1772 :
    ∀ (i K d : Nat) (B : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_862 i K d B) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_878 i K d B

private theorem ec60404_5613_1_1774 :
    ∀ (i K d : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) ec60404_5613_1_128 (ec60404_5613_1_1079 i K d B) :=
  fun (i K d : Nat) (B : Real) ↦ ec60404_5613_1_1116 i K d B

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

private theorem ec60404_5613_1_1815 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1752 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1752 z)).2.1

private theorem ec60404_5613_1_1821 :
    ∀ (z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1816 z) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_1816 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_1816 z)

private theorem ec60404_5613_1_1822 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_1802 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_1802 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_5613_1_127)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_5613_1_1802 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_5613_1_127) :=
  fun (z : Nat) ↦ ec60404_5613_1_110 (ec60404_5613_1_1802 z) ec60404_5613_1_127

private theorem ec60404_5613_1_1824 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_5613_1_1802 z) ec60404_5613_1_180 → False) → @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_5613_1_1802 z) ec60404_5613_1_180

private theorem ec60404_5613_1_1827 :
    ∀ (z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_5613_1_1816 z)) (ec60404_5613_1_1816 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_1816 z)

private theorem ec60404_5613_1_1830 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_80)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_80)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_80) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1736 z ec60404_5613_1_80 (@Eq.refl Bool Bool.true)).2

private theorem ec60404_5613_1_1831 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1736 z ec60404_5613_1_75 (@Eq.refl Bool Bool.true)).2

private theorem ec60404_5613_1_1832 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1736 z ec60404_5613_1_89 (@Eq.refl Bool Bool.true)).2

private theorem ec60404_5613_1_1836 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1832 z).1

private theorem ec60404_5613_1_1838 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1831 z).2.1

private theorem ec60404_5613_1_1839 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1832 z).2.1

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

private theorem ec60404_5613_1_1900 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1802 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1787 i K d B (ec60404_5613_1_1802 z) (ec60404_5613_1_1785 i K d B) (ec60404_5613_1_1784 i K d B (nat_lit 1) (ec60404_5613_1_1802 z) (ec60404_5613_1_1886 i K d B z genericMarker))

private theorem ec60404_5613_1_1901 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_5613_1_1850 z (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_5613_1_1894 z)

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

private theorem ec60404_5613_1_1910 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_1729 K hk

private theorem ec60404_5613_1_1914 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1721 i hi

private theorem ec60404_5613_1_1917 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1725 i hi

private theorem ec60404_5613_1_1925 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1724 i hi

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

private theorem ec60404_5613_1_1997 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_248 → @LE.le Real Real.instLE ec60404_5613_1_248 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_248))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) ec60404_5613_1_248)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_248))))))))) :=
  fun (m : Nat) ↦ (ec60404_5613_1_1966 m).2.2.2.2

private theorem ec60404_5613_1_2005 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1895 i K d B z genericMarker

private theorem ec60404_5613_1_2006 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_41 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1887 i K d B z genericMarker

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

private theorem ec60404_5613_1_2032 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2023 z m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2023 z m))) (ec60404_5613_1_2023 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_5613_1_2023 z m)

private theorem ec60404_5613_1_2035 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2013 z m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2013 z m))) (ec60404_5613_1_2013 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_5613_1_2013 z m)

private theorem ec60404_5613_1_2037 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1971 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1971 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)

private theorem ec60404_5613_1_2043 :
    ∀ (z m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_2018 z m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2018 z m) y) c :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2018 z m)

private theorem ec60404_5613_1_2045 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) :=
  fun (z m : Nat) ↦ (ec60404_5613_1_2037 z m).1

private theorem ec60404_5613_1_2046 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2013 z m)) :=
  fun (z m : Nat) ↦ (ec60404_5613_1_2035 z m).1

private theorem ec60404_5613_1_2049 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1749 z) → @LE.le Real Real.instLE (ec60404_5613_1_1749 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1749 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1749 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1749 z) (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2050 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1773 z) (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2051 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1762 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1762 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2053 :
    ∀ (z m : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_2015 z m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_2015 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_5613_1_2015 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (z m : Nat) ↦ ec60404_5613_1_81 (nat_lit 2) (ec60404_5613_1_2015 z m)

private theorem ec60404_5613_1_2054 :
    ∀ (d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2019 z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2019 z m)))))))))))))) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_414 d (ec60404_5613_1_2019 z m)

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

private theorem ec60404_5613_1_2104 :
    ∀ (d z m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_2096 d z m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2096 d z m) y) c :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2105 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast i) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (i d z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_5613_1_2071 d z m) i).2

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

private theorem ec60404_5613_1_2160 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2040 z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (ec60404_5613_1_2040 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2040 z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2040 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2040 z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2040 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2040 z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2040 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2040 z m) → @LE.le Real Real.instLE (ec60404_5613_1_2040 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2040 z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2040 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2040 z m)))))))))))))) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2112 i d z m (ec60404_5613_1_2040 z m)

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

private theorem ec60404_5613_1_2208 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2203 i d B z m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_2203 i d B z m)

private theorem ec60404_5613_1_2209 :
    ∀ (i d : Nat) (B : Real) (z m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_2203 i d B z m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2203 i d B z m) y) c :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2203 i d B z m)

private theorem ec60404_5613_1_2218 :
    ∀ (d z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2079 d z m)

private theorem ec60404_5613_1_2222 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2211 i d B z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_2211 i d B z m) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_2211 i d B z m)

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

private theorem ec60404_5613_1_2251 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)

private theorem ec60404_5613_1_2252 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_424 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)

private theorem ec60404_5613_1_2254 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) d t :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)

private theorem ec60404_5613_1_2255 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)

private theorem ec60404_5613_1_2256 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2258 :
    ∀ (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.mul (Nat.succ n) k) s :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2259 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2260 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2261 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2262 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2263 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2264 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_2253 z m)

private theorem ec60404_5613_1_2267 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) ec60404_5613_1_127 ec60404_5613_1_435 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_127) (Nat.mul n ec60404_5613_1_435) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2260 z m ec60404_5613_1_127 ec60404_5613_1_435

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

private theorem ec60404_5613_1_2314 :
    ∀ (i d : Nat) (B : Real) (z m l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) ec60404_5613_1_258 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) (Nat.add ec60404_5613_1_258 l) (Bool.or s t) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2305 i d B z m ec60404_5613_1_258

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

private theorem ec60404_5613_1_2399 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_406 (ec60404_5613_1_2241 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_406 (ec60404_5613_1_1802 z) (ec60404_5613_1_2241 z m) (ec60404_5613_1_2251 z m)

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

private theorem ec60404_5613_1_2480 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_373 (ec60404_5613_1_2197 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_373 (ec60404_5613_1_2028 m) (ec60404_5613_1_2197 z m) (ec60404_5613_1_2399 z m)

private theorem ec60404_5613_1_2490 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m) ec60404_5613_1_15 ec60404_5613_1_309 :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2293 i d B z m ec60404_5613_1_15 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_309 (ec60404_5613_1_2436 i d B z m)

private theorem ec60404_5613_1_2491 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2186 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 ec60404_5613_1_15) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2299 i d B z m ec60404_5613_1_15 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_309 (ec60404_5613_1_2436 i d B z m)

private theorem ec60404_5613_1_2501 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_344 (ec60404_5613_1_2149 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_344 (ec60404_5613_1_2055 z m) (ec60404_5613_1_2149 z m) (ec60404_5613_1_2480 z m)

private theorem ec60404_5613_1_2507 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2285 i d B z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 (nat_lit 1)) :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2291 i d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_2490 i d B z m)

private theorem ec60404_5613_1_2514 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 ec60404_5613_1_261) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2255 z m ec60404_5613_1_261 (ec60404_5613_1_1752 z) (ec60404_5613_1_2109 z m) (ec60404_5613_1_2501 z m)

private theorem ec60404_5613_1_2515 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_261 (ec60404_5613_1_2109 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_261 (ec60404_5613_1_1752 z) (ec60404_5613_1_2109 z m) (ec60404_5613_1_2501 z m)

private theorem ec60404_5613_1_2538 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_234 (ec60404_5613_1_1871 z) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_234 (ec60404_5613_1_2058 z m) (ec60404_5613_1_1871 z) (ec60404_5613_1_2515 z m)

private theorem ec60404_5613_1_2541 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_196) Bool.true :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2310 i d B z m ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_2307 i d B z m) (ec60404_5613_1_2507 i d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec60404_5613_1_2544 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_163 (ec60404_5613_1_1843 z) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_163 (ec60404_5613_1_1799 z) (ec60404_5613_1_1843 z) (ec60404_5613_1_2538 z m)

private theorem ec60404_5613_1_2548 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_70 ec60404_5613_1_611 :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_70 (ec60404_5613_1_1797 z) ec60404_5613_1_611 (ec60404_5613_1_2544 z m)

private theorem ec60404_5613_1_2554 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2210 i d B z m (ec60404_5613_1_52 K)) (ec60404_5613_1_2216 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2210 i d B z m (ec60404_5613_1_52 K)) (ec60404_5613_1_2216 i K d B z m) (ec60404_5613_1_2225 i K d B z m) (ec60404_5613_1_2209 i d B z m (ec60404_5613_1_52 K) (ec60404_5613_1_2211 i d B z m) (ec60404_5613_1_392 K) (ec60404_5613_1_2225 i K d B z m) (ec60404_5613_1_2208 i d B z m) (ec60404_5613_1_98 K) (ec60404_5613_1_57 K (ec60404_5613_1_2211 i d B z m) ec60404_5613_1_127 (ec60404_5613_1_2211 i d B z m) (ec60404_5613_1_2222 i d B z m))) (ec60404_5613_1_90 K (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_392 K) (ec60404_5613_1_2211 i d B z m) (ec60404_5613_1_2225 i K d B z m) (ec60404_5613_1_98 K) (ec60404_5613_1_2208 i d B z m) (ec60404_5613_1_293 K (ec60404_5613_1_2211 i d B z m) (ec60404_5613_1_2211 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_2211 i d B z m))))

private theorem ec60404_5613_1_2556 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_26 ec60404_5613_1_290 :=
  fun (z m : Nat) ↦ ec60404_5613_1_2254 z m ec60404_5613_1_26 ec60404_5613_1_445 ec60404_5613_1_290 (ec60404_5613_1_2548 z m)

private theorem ec60404_5613_1_2557 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec60404_5613_1_2096 d z m) ec60404_5613_1_127 (ec60404_5613_1_54 i) (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2104 d z m ec60404_5613_1_127 (ec60404_5613_1_2114 d z m) ec60404_5613_1_127 (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2100 d z m) ec60404_5613_1_131 (ec60404_5613_1_2125 d z m)) (ec60404_5613_1_2100 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2101 d z m (ec60404_5613_1_54 i)) (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2133 i d z m) (ec60404_5613_1_2104 d z m (ec60404_5613_1_54 i) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2133 i d z m) (ec60404_5613_1_2100 d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_72 i (ec60404_5613_1_2114 d z m) ec60404_5613_1_127 (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2125 d z m))) (ec60404_5613_1_2375 i d z m)) (ec60404_5613_1_2440 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_1917 i hi)

private theorem ec60404_5613_1_2559 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2255 z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954352600)) (ec60404_5613_1_2556 z m)

private theorem ec60404_5613_1_2562 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 d_1) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)

private theorem ec60404_5613_1_2563 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 d_1) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)

private theorem ec60404_5613_1_2565 :
    ∀ (i K d : Nat) (B : Real) (z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198614452666014365414300029997433841987532934065834793393200) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) d_1 t :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)

private theorem ec60404_5613_1_2566 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)

private theorem ec60404_5613_1_2567 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2568 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2569 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2570 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2571 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2572 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2573 :
    ∀ (i K d : Nat) (B : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2574 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add k l) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2575 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2576 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2577 :
    ∀ (i K d : Nat) (B : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2578 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2564 i K d B z m)

private theorem ec60404_5613_1_2579 :
    ∀ (i K d : Nat) (B : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_127 ec60404_5613_1_1003 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_127) (Nat.mul n ec60404_5613_1_1003) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2567 i K d B z m ec60404_5613_1_127 ec60404_5613_1_1003

private theorem ec60404_5613_1_2580 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1946 m)) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) y)) (Nat.add k l) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2576 i K d B z m (ec60404_5613_1_1946 m)

private theorem ec60404_5613_1_2582 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LE.le Real Real.instLE (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) :=
  fun (i K d : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec60404_5613_1_2018 z m) ec60404_5613_1_176 (ec60404_5613_1_401 d) (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec60404_5613_1_2018 z m) (nat_lit 2) ec60404_5613_1_127 (ec60404_5613_1_2018 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2033 z m ec60404_5613_1_127) (ec60404_5613_1_2018 z m) (ec60404_5613_1_2016 z m) (ec60404_5613_1_2043 z m ec60404_5613_1_127 (ec60404_5613_1_2016 z m) ec60404_5613_1_127 (ec60404_5613_1_2016 z m) (ec60404_5613_1_2243 z m) ec60404_5613_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_2016 z m))) (ec60404_5613_1_2243 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2033 z m (ec60404_5613_1_401 d)) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2043 z m (ec60404_5613_1_401 d) (ec60404_5613_1_2016 z m) (ec60404_5613_1_542 d) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2243 z m) (ec60404_5613_1_409 d) (ec60404_5613_1_1974 m (ec60404_5613_1_1816 z) (ec60404_5613_1_542 d) (ec60404_5613_1_1922 d z) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_401 d) (ec60404_5613_1_1816 z) ec60404_5613_1_127 (ec60404_5613_1_1816 z) (ec60404_5613_1_1821 z)))) (ec60404_5613_1_2352 d z m)) (ec60404_5613_1_2383 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_200 (ec60404_5613_1_647 d) (Nat.add ec60404_5613_1_500 ec60404_5613_1_594) ec60404_5613_1_176 (ec60404_5613_1_401 d) (Nat.mul (nat_lit 2) ec60404_5613_1_268) ec60404_5613_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_733 d) ec60404_5613_1_127 ec60404_5613_1_268 (nat_lit 2) (ec60404_5613_1_745 d ec60404_5613_1_22 ec60404_5613_1_127 (ec60404_5613_1_461 d) (ec60404_5613_1_1236 d))) (ec60404_5613_1_730 d (nat_lit 1) (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_5613_1_1402 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_733 d) ec60404_5613_1_500 ec60404_5613_1_594 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_733 d) ec60404_5613_1_127 (ec60404_5613_1_53 d) ec60404_5613_1_316 ec60404_5613_1_352 (ec60404_5613_1_1405 d) (ec60404_5613_1_745 d ec60404_5613_1_94 (ec60404_5613_1_53 d) (ec60404_5613_1_570 d) (ec60404_5613_1_741 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_589 d) (ec60404_5613_1_360 ec60404_5613_1_578) ec60404_5613_1_127 (ec60404_5613_1_53 d) ec60404_5613_1_196 ec60404_5613_1_338 (ec60404_5613_1_655 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1339 d)) (ec60404_5613_1_666 d ec60404_5613_1_63 (ec60404_5613_1_53 d) ec60404_5613_1_489 (ec60404_5613_1_654 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_661 d) ec60404_5613_1_345 ec60404_5613_1_578 Bool.false Bool.false (ec60404_5613_1_673 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_661 d)) (ec60404_5613_1_655 d ec60404_5613_1_15 ec60404_5613_1_171 ec60404_5613_1_309 (ec60404_5613_1_1130 d)) ec60404_5613_1_566) (ec60404_5613_1_673 d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_171 ec60404_5613_1_127) (ec60404_5613_1_53 d) ec60404_5613_1_437 ec60404_5613_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_661 d) ec60404_5613_1_171 ec60404_5613_1_127 ec60404_5613_1_281 ec60404_5613_1_204 (ec60404_5613_1_666 d ec60404_5613_1_15 ec60404_5613_1_171 ec60404_5613_1_309 (ec60404_5613_1_1130 d)) (ec60404_5613_1_666 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1339 d))) (ec60404_5613_1_655 d ec60404_5613_1_63 (ec60404_5613_1_53 d) ec60404_5613_1_489 (ec60404_5613_1_654 d)) (ec60404_5613_1_112 d hd).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_733 d) (ec60404_5613_1_276 d) (ec60404_5613_1_401 d) ec60404_5613_1_508 ec60404_5613_1_241 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_733 d) (ec60404_5613_1_53 d) ec60404_5613_1_127 ec60404_5613_1_334 ec60404_5613_1_316 (ec60404_5613_1_730 d ec60404_5613_1_94 (ec60404_5613_1_53 d) (ec60404_5613_1_570 d) (ec60404_5613_1_741 d)) (ec60404_5613_1_1405 d)) (ec60404_5613_1_745 d (nat_lit 1) (ec60404_5613_1_401 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_5613_1_1402 d)) (ec60404_5613_1_262 d))))

private theorem ec60404_5613_1_2586 :
    ∀ (i d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2295 i d B z m) (Nat.add ec60404_5613_1_479 ec60404_5613_1_308) Bool.false :=
  fun (i d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2295 i d B z m) (ec60404_5613_1_2189 i d B z m) (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_479 ec60404_5613_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_2295 i d B z m) ec60404_5613_1_127 (ec60404_5613_1_2185 i d B z m) ec60404_5613_1_204 ec60404_5613_1_338 (ec60404_5613_1_2299 i d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_2490 i d B z m)) (ec60404_5613_1_2299 i d B z m ec60404_5613_1_63 (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2199 i d B z m) (ec60404_5613_1_2296 i d B z m))) (ec60404_5613_1_2291 i d B z m ec60404_5613_1_15 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_309 (ec60404_5613_1_2436 i d B z m)) (ec60404_5613_1_2191 i d B z m)

private theorem ec60404_5613_1_2597 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_977 (ec60404_5613_1_2560 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_977 (ec60404_5613_1_2028 m) (ec60404_5613_1_2560 i K d B z m) (ec60404_5613_1_2566 i K d B z m)

private theorem ec60404_5613_1_2603 :
    ∀ (i d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2203 i d B z m) :=
  fun (i d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_170 (ec60404_5613_1_2203 i d B z m) ec60404_5613_1_328 (ec60404_5613_1_121 ec60404_5613_1_127 (ec60404_5613_1_2186 i d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec60404_5613_1_2292 i d B z m ec60404_5613_1_709 ec60404_5613_1_127 (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_196 ec60404_5613_1_281 (ec60404_5613_1_2507 i d B z m) (ec60404_5613_1_2491 i d B z m) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_2319 i d B z m Bool.true Bool.false (ec60404_5613_1_2310 i d B z m (ec60404_5613_1_2185 i d B z m) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_2307 i d B z m) (ec60404_5613_1_2438 i d B z m) (ec60404_5613_1_2386 i d hi B z m)) (ec60404_5613_1_2586 i d B z m))))

private theorem ec60404_5613_1_2616 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_970 (ec60404_5613_1_2558 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_970 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2558 i K d B z m) (ec60404_5613_1_2597 i K d B z m)

private theorem ec60404_5613_1_2631 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_959 (ec60404_5613_1_2555 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_959 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2555 i K d B z m) (ec60404_5613_1_2616 i K d B z m)

private theorem ec60404_5613_1_2642 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_945 (ec60404_5613_1_2553 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_945 (ec60404_5613_1_1998 z m) (ec60404_5613_1_2553 i K d B z m) (ec60404_5613_1_2631 i K d B z m)

private theorem ec60404_5613_1_2651 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_939 (ec60404_5613_1_2552 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_939 (ec60404_5613_1_125 i) (ec60404_5613_1_2552 i K d B z m) (ec60404_5613_1_2642 i K d B z m)

private theorem ec60404_5613_1_2662 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_927 (ec60404_5613_1_2550 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_927 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2550 i K d B z m) (ec60404_5613_1_2651 i K d B z m)

private theorem ec60404_5613_1_2671 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2096 d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_919) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_919 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2549 i K d B z m) (ec60404_5613_1_2662 i K d B z m)

private theorem ec60404_5613_1_2672 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_919 (ec60404_5613_1_2549 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_919 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2549 i K d B z m) (ec60404_5613_1_2662 i K d B z m)

private theorem ec60404_5613_1_2673 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2096 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_919) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_919 (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2549 i K d B z m) (ec60404_5613_1_2662 i K d B z m)

private theorem ec60404_5613_1_2693 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2111 i d z m) ec60404_5613_1_1294 → @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1306 ec60404_5613_1_1294) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2572 i K d B z m (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) ec60404_5613_1_1306 ec60404_5613_1_1294 (ec60404_5613_1_2673 i K d B z m)

private theorem ec60404_5613_1_2712 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_910 (ec60404_5613_1_2547 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_910 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2547 i K d B z m) (ec60404_5613_1_2672 i K d B z m)

private theorem ec60404_5613_1_2713 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2047 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_910) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_910 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2547 i K d B z m) (ec60404_5613_1_2672 i K d B z m)

private theorem ec60404_5613_1_2714 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2047 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_910) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_910 (ec60404_5613_1_2047 z m) (ec60404_5613_1_2547 i K d B z m) (ec60404_5613_1_2672 i K d B z m)

private theorem ec60404_5613_1_2721 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_125 i) (ec60404_5613_1_2181 i d B z m))) (Nat.add ec60404_5613_1_1314 ec60404_5613_1_1324) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2576 i K d B z m (ec60404_5613_1_125 i) (ec60404_5613_1_2181 i d B z m) ec60404_5613_1_1314 ec60404_5613_1_1324 (ec60404_5613_1_2563 i K d B z m ec60404_5613_1_939 (ec60404_5613_1_125 i) (ec60404_5613_1_2552 i K d B z m) (ec60404_5613_1_2642 i K d B z m)) (ec60404_5613_1_2563 i K d B z m ec60404_5613_1_970 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2558 i K d B z m) (ec60404_5613_1_2597 i K d B z m))

private theorem ec60404_5613_1_2733 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_2047 z m))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1304) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_2047 z m) ec60404_5613_1_1304 (nat_lit 65536) (ec60404_5613_1_2714 i K d B z m)

private theorem ec60404_5613_1_2745 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2188 i d B z m) ec60404_5613_1_1321 → @Eq Real (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2194 i d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1555 ec60404_5613_1_1321) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2194 i d B z m) (ec60404_5613_1_2188 i d B z m) ec60404_5613_1_1555 ec60404_5613_1_1321 (ec60404_5613_1_2721 i K d B z m)

private theorem ec60404_5613_1_2746 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2203 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_897) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_897 (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2545 i K d B z m) (ec60404_5613_1_2712 i K d B z m)

private theorem ec60404_5613_1_2747 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2203 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_897) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_897 (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2545 i K d B z m) (ec60404_5613_1_2712 i K d B z m)

private theorem ec60404_5613_1_2748 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_897 (ec60404_5613_1_2545 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_897 (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2545 i K d B z m) (ec60404_5613_1_2712 i K d B z m)

private theorem ec60404_5613_1_2757 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2062 z m) ec60404_5613_1_1422 → @LT.lt Real Real.instLT (ec60404_5613_1_2088 z m) (ec60404_5613_1_2062 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1307 ec60404_5613_1_1422) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_2088 z m) (ec60404_5613_1_2062 z m) ec60404_5613_1_1307 ec60404_5613_1_1422 (ec60404_5613_1_2733 i K d B z m)

private theorem ec60404_5613_1_2775 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2216 i K d B z m) ec60404_5613_1_1266 → @LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2216 i K d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1299 ec60404_5613_1_1266) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2572 i K d B z m (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2216 i K d B z m) ec60404_5613_1_1299 ec60404_5613_1_1266 (ec60404_5613_1_2746 i K d B z m)

private theorem ec60404_5613_1_2793 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_894 (ec60404_5613_1_2543 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_894 (ec60404_5613_1_2023 z m) (ec60404_5613_1_2543 i K d B z m) (ec60404_5613_1_2748 i K d B z m)

private theorem ec60404_5613_1_2794 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2023 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_894) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_894 (ec60404_5613_1_2023 z m) (ec60404_5613_1_2543 i K d B z m) (ec60404_5613_1_2748 i K d B z m)

private theorem ec60404_5613_1_2795 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2023 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_894) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_894 (ec60404_5613_1_2023 z m) (ec60404_5613_1_2543 i K d B z m) (ec60404_5613_1_2748 i K d B z m)

private theorem ec60404_5613_1_2812 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1998 z m)) ec60404_5613_1_1316 → @Eq Real (ec60404_5613_1_2023 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1998 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1296 ec60404_5613_1_1316) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2023 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1998 z m)) ec60404_5613_1_1296 ec60404_5613_1_1316 (ec60404_5613_1_2794 i K d B z m)

private theorem ec60404_5613_1_2827 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2111 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_883) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_883 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2542 i K d B z m) (ec60404_5613_1_2793 i K d B z m)

private theorem ec60404_5613_1_2828 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2111 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_883) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_883 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2542 i K d B z m) (ec60404_5613_1_2793 i K d B z m)

private theorem ec60404_5613_1_2829 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_883 (ec60404_5613_1_2542 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_883 (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2542 i K d B z m) (ec60404_5613_1_2793 i K d B z m)

private theorem ec60404_5613_1_2849 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2108 i d z m) ec60404_5613_1_1259 → @Eq Real (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2111 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1291 ec60404_5613_1_1259) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2108 i d z m) ec60404_5613_1_1291 ec60404_5613_1_1259 (ec60404_5613_1_2828 i K d B z m)

private theorem ec60404_5613_1_2858 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2001 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_864) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_864 (ec60404_5613_1_2001 m) (ec60404_5613_1_2540 i K d B z m) (ec60404_5613_1_2829 i K d B z m)

private theorem ec60404_5613_1_2859 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2001 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_864) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_864 (ec60404_5613_1_2001 m) (ec60404_5613_1_2540 i K d B z m) (ec60404_5613_1_2829 i K d B z m)

private theorem ec60404_5613_1_2860 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_864 (ec60404_5613_1_2540 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_864 (ec60404_5613_1_2001 m) (ec60404_5613_1_2540 i K d B z m) (ec60404_5613_1_2829 i K d B z m)

private theorem ec60404_5613_1_2870 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2028 m) ec60404_5613_1_1332 → @Eq Real (ec60404_5613_1_2028 m) (ec60404_5613_1_2001 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1289 ec60404_5613_1_1332) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2001 m) (ec60404_5613_1_2028 m) ec60404_5613_1_1289 ec60404_5613_1_1332 (ec60404_5613_1_2859 i K d B z m)

private theorem ec60404_5613_1_2877 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2194 i d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1555 ec60404_5613_1_1321) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2745 i K d B z m (ec60404_5613_1_2562 i K d B z m ec60404_5613_1_959 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2555 i K d B z m) (ec60404_5613_1_2616 i K d B z m))

private theorem ec60404_5613_1_2879 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2220 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_859) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_859 (ec60404_5613_1_2220 i K d B z m) (ec60404_5613_1_2537 i K d B z m) (ec60404_5613_1_2860 i K d B z m)

private theorem ec60404_5613_1_2880 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_859 (ec60404_5613_1_2537 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_859 (ec60404_5613_1_2220 i K d B z m) (ec60404_5613_1_2537 i K d B z m) (ec60404_5613_1_2860 i K d B z m)

private theorem ec60404_5613_1_2881 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2220 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_859) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_859 (ec60404_5613_1_2220 i K d B z m) (ec60404_5613_1_2537 i K d B z m) (ec60404_5613_1_2860 i K d B z m)

private theorem ec60404_5613_1_2882 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1555 ec60404_5613_1_1321) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2877 i K d B z m (ec60404_5613_1_2425 i d hi B z m)

private theorem ec60404_5613_1_2897 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2220 i K d B z m))) (Nat.mul (nat_lit 4) ec60404_5613_1_1282) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_2220 i K d B z m) ec60404_5613_1_1282 (nat_lit 4) (ec60404_5613_1_2881 i K d B z m)

private theorem ec60404_5613_1_2898 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1613) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1613 Bool.false (nat_lit 199) (ec60404_5613_1_2882 i K d hi B z m)

private theorem ec60404_5613_1_2900 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2203 i d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1318 ec60404_5613_1_1302) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2203 i d B z m) ec60404_5613_1_1318 ec60404_5613_1_1302 (ec60404_5613_1_2563 i K d B z m ec60404_5613_1_959 (ec60404_5613_1_2188 i d B z m) (ec60404_5613_1_2555 i K d B z m) (ec60404_5613_1_2616 i K d B z m)) (ec60404_5613_1_2747 i K d B z m)

private theorem ec60404_5613_1_2908 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2217 i d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_852) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_852 (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2516 i K d B z m) (ec60404_5613_1_2880 i K d B z m)

private theorem ec60404_5613_1_2909 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2217 i d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_852) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_852 (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2516 i K d B z m) (ec60404_5613_1_2880 i K d B z m)

private theorem ec60404_5613_1_2910 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_852 (ec60404_5613_1_2516 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_852 (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2516 i K d B z m) (ec60404_5613_1_2880 i K d B z m)

private theorem ec60404_5613_1_2921 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2015 z m) ec60404_5613_1_1213 → @LT.lt Real Real.instLT (ec60404_5613_1_2229 i K d B z m) (ec60404_5613_1_2015 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1286 ec60404_5613_1_1213) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_2229 i K d B z m) (ec60404_5613_1_2015 z m) ec60404_5613_1_1286 ec60404_5613_1_1213 (ec60404_5613_1_2897 i K d B z m)

private theorem ec60404_5613_1_2923 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2028 m) (ec60404_5613_1_2001 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1289 ec60404_5613_1_1332) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2870 i K d B z m (ec60404_5613_1_2562 i K d B z m ec60404_5613_1_977 (ec60404_5613_1_2028 m) (ec60404_5613_1_2560 i K d B z m) (ec60404_5613_1_2566 i K d B z m))

private theorem ec60404_5613_1_2926 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1289 ec60404_5613_1_1332) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2923 i K d B z m (ec60404_5613_1_2245 m)

private theorem ec60404_5613_1_2932 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq Real (ec60404_5613_1_2217 i d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1272 (nat_lit 0)) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2217 i d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_1272 (nat_lit 0) (ec60404_5613_1_2908 i K d B z m)

private theorem ec60404_5613_1_2933 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2220 i K d B z m) ec60404_5613_1_1281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2220 i K d B z m)) (Nat.add ec60404_5613_1_1271 ec60404_5613_1_1281) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2220 i K d B z m) ec60404_5613_1_1271 ec60404_5613_1_1281 (ec60404_5613_1_2909 i K d B z m)

private theorem ec60404_5613_1_2936 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2059 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1310 ec60404_5613_1_1308) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) ec60404_5613_1_1310 ec60404_5613_1_1308 (ec60404_5613_1_2563 i K d B z m ec60404_5613_1_927 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2550 i K d B z m) (ec60404_5613_1_2651 i K d B z m)) (ec60404_5613_1_2671 i K d B z m)

private theorem ec60404_5613_1_2937 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1310 ec60404_5613_1_1308) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2936 i K d B z m (ec60404_5613_1_2079 d z m)

private theorem ec60404_5613_1_2939 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2216 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_834) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_834 (ec60404_5613_1_2216 i K d B z m) (ec60404_5613_1_2510 i K d B z m) (ec60404_5613_1_2910 i K d B z m)

private theorem ec60404_5613_1_2940 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_834 (ec60404_5613_1_2510 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_834 (ec60404_5613_1_2216 i K d B z m) (ec60404_5613_1_2510 i K d B z m) (ec60404_5613_1_2910 i K d B z m)

private theorem ec60404_5613_1_2941 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2216 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_834) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_834 (ec60404_5613_1_2216 i K d B z m) (ec60404_5613_1_2510 i K d B z m) (ec60404_5613_1_2910 i K d B z m)

private theorem ec60404_5613_1_2947 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 39321599)) ec60404_5613_1_1542) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1542 Bool.false (nat_lit 39321599) (ec60404_5613_1_2926 i K d B z m)

private theorem ec60404_5613_1_2949 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2217 i d B z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1272 (nat_lit 0)) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2932 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_2564 i K d B z m))

private theorem ec60404_5613_1_2952 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1272 (nat_lit 0)) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2949 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2203 i d B z m) Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_5613_1_2203 i d B z m) ec60404_5613_1_171 Bool.false (nat_lit 0) (nat_lit 1) ec60404_5613_1_113))

private theorem ec60404_5613_1_2957 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 299)) ec60404_5613_1_1541) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1541 Bool.false (nat_lit 299) (ec60404_5613_1_2937 i K d B z m)

private theorem ec60404_5613_1_2961 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2220 i K d B z m)) ec60404_5613_1_1511 → @Eq Real (ec60404_5613_1_2216 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2220 i K d B z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1267 ec60404_5613_1_1511) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2216 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2220 i K d B z m)) ec60404_5613_1_1267 ec60404_5613_1_1511 (ec60404_5613_1_2939 i K d B z m)

private theorem ec60404_5613_1_2962 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1624 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1545 ec60404_5613_1_1624) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1545 ec60404_5613_1_1624 Bool.false Bool.false (ec60404_5613_1_2947 i K d B z m)

private theorem ec60404_5613_1_2968 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1318 ec60404_5613_1_1302) Bool.true :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2900 i K d B z m (ec60404_5613_1_121 (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2186 i d B z m) (ec60404_5613_1_2386 i d hi B z m) (ec60404_5613_1_2292 i d B z m (ec60404_5613_1_326 ec60404_5613_1_596) (ec60404_5613_1_2185 i d B z m) (ec60404_5613_1_2186 i d B z m) ec60404_5613_1_332 ec60404_5613_1_281 (ec60404_5613_1_2438 i d B z m) (ec60404_5613_1_2491 i d B z m) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_2314 i d B z m ec60404_5613_1_596 Bool.true Bool.false (ec60404_5613_1_2541 i d B z m) (ec60404_5613_1_2586 i d B z m))))

private theorem ec60404_5613_1_2970 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2023 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1998 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1296 ec60404_5613_1_1316) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2812 i K d B z m (ec60404_5613_1_2563 i K d B z m ec60404_5613_1_945 (ec60404_5613_1_1998 z m) (ec60404_5613_1_2553 i K d B z m) (ec60404_5613_1_2631 i K d B z m))

private theorem ec60404_5613_1_2971 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1296 ec60404_5613_1_1316) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2970 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec60404_5613_1_1998 z m))

private theorem ec60404_5613_1_2972 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2067 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_825) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_825 (ec60404_5613_1_2067 z m) (ec60404_5613_1_2508 i K d B z m) (ec60404_5613_1_2940 i K d B z m)

private theorem ec60404_5613_1_2973 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2067 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_825) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_825 (ec60404_5613_1_2067 z m) (ec60404_5613_1_2508 i K d B z m) (ec60404_5613_1_2940 i K d B z m)

private theorem ec60404_5613_1_2974 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_825 (ec60404_5613_1_2508 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_825 (ec60404_5613_1_2067 z m) (ec60404_5613_1_2508 i K d B z m) (ec60404_5613_1_2940 i K d B z m)

private theorem ec60404_5613_1_2975 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 299)) ec60404_5613_1_1280) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1280 Bool.false (nat_lit 299) (ec60404_5613_1_2952 i K d B z m)

private theorem ec60404_5613_1_2984 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1544) Bool.true :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1544 Bool.true (nat_lit 199) (ec60404_5613_1_2968 i K d hi B z m)

private theorem ec60404_5613_1_2985 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1540) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1540 Bool.false (nat_lit 99) (ec60404_5613_1_2971 i K d B z m)

private theorem ec60404_5613_1_2986 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2023 z m) ec60404_5613_1_1297 → @Eq Real (ec60404_5613_1_2067 z m) (ec60404_5613_1_2023 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1264 ec60404_5613_1_1297) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2067 z m) (ec60404_5613_1_2023 z m) ec60404_5613_1_1264 ec60404_5613_1_1297 (ec60404_5613_1_2972 i K d B z m)

private theorem ec60404_5613_1_2993 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1290 ec60404_5613_1_1427) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1290 ec60404_5613_1_1427 Bool.false Bool.false (ec60404_5613_1_2975 i K d B z m)

private theorem ec60404_5613_1_2995 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2108 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_815) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_815 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2505 i K d B z m) (ec60404_5613_1_2974 i K d B z m)

private theorem ec60404_5613_1_2996 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2108 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_815) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_815 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2505 i K d B z m) (ec60404_5613_1_2974 i K d B z m)

private theorem ec60404_5613_1_2997 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_815 (ec60404_5613_1_2505 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_815 (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2505 i K d B z m) (ec60404_5613_1_2974 i K d B z m)

private theorem ec60404_5613_1_3005 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1500 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1549 ec60404_5613_1_1500) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1549 ec60404_5613_1_1500 Bool.true Bool.true (ec60404_5613_1_2984 i K d hi B z m)

private theorem ec60404_5613_1_3006 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1596 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1543 ec60404_5613_1_1596) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1543 ec60404_5613_1_1596 Bool.false Bool.false (ec60404_5613_1_2985 i K d B z m)

private theorem ec60404_5613_1_3014 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2067 z m) ec60404_5613_1_1262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2067 z m)) (Nat.add ec60404_5613_1_1259 ec60404_5613_1_1262) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2067 z m) ec60404_5613_1_1259 ec60404_5613_1_1262 (ec60404_5613_1_2995 i K d B z m)

private theorem ec60404_5613_1_3015 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2096 d z m)) ec60404_5613_1_1306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2096 d z m))) (Nat.add ec60404_5613_1_1261 ec60404_5613_1_1306) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2576 i K d B z m (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2096 d z m) ec60404_5613_1_1261 ec60404_5613_1_1306 (ec60404_5613_1_2996 i K d B z m)

private theorem ec60404_5613_1_3020 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_774 (ec60404_5613_1_2503 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_774 (ec60404_5613_1_2003 z m) (ec60404_5613_1_2503 i K d B z m) (ec60404_5613_1_2997 i K d B z m)

private theorem ec60404_5613_1_3021 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2003 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_774) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_774 (ec60404_5613_1_2003 z m) (ec60404_5613_1_2503 i K d B z m) (ec60404_5613_1_2997 i K d B z m)

private theorem ec60404_5613_1_3022 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2003 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_774) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_774 (ec60404_5613_1_2003 z m) (ec60404_5613_1_2503 i K d B z m) (ec60404_5613_1_2997 i K d B z m)

private theorem ec60404_5613_1_3028 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2003 z m))) ec60404_5613_1_1252 :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2571 i K d B z m (ec60404_5613_1_2003 z m) ec60404_5613_1_1252 (ec60404_5613_1_3021 i K d B z m)

private theorem ec60404_5613_1_3029 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2029 z m) ec60404_5613_1_1184 → @Eq Real (ec60404_5613_1_2003 z m) (ec60404_5613_1_2029 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1253 ec60404_5613_1_1184) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2003 z m) (ec60404_5613_1_2029 z m) ec60404_5613_1_1253 ec60404_5613_1_1184 (ec60404_5613_1_3022 i K d B z m)

private theorem ec60404_5613_1_3034 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2213 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_760) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_760 (ec60404_5613_1_2213 i K d B z m) (ec60404_5613_1_2494 i K d B z m) (ec60404_5613_1_3020 i K d B z m)

private theorem ec60404_5613_1_3035 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2213 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_760) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_760 (ec60404_5613_1_2213 i K d B z m) (ec60404_5613_1_2494 i K d B z m) (ec60404_5613_1_3020 i K d B z m)

private theorem ec60404_5613_1_3036 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_760 (ec60404_5613_1_2494 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_760 (ec60404_5613_1_2213 i K d B z m) (ec60404_5613_1_2494 i K d B z m) (ec60404_5613_1_3020 i K d B z m)

private theorem ec60404_5613_1_3039 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2013 z m) ec60404_5613_1_1209 → @Eq Real (ec60404_5613_1_2013 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2003 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1252 ec60404_5613_1_1209) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2003 z m)) (ec60404_5613_1_2013 z m) ec60404_5613_1_1252 ec60404_5613_1_1209 (ec60404_5613_1_3028 i K d B z m)

private theorem ec60404_5613_1_3041 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2216 i K d B z m) ec60404_5613_1_1266 → @Eq Real (ec60404_5613_1_2213 i K d B z m) (ec60404_5613_1_2216 i K d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1248 ec60404_5613_1_1266) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2213 i K d B z m) (ec60404_5613_1_2216 i K d B z m) ec60404_5613_1_1248 ec60404_5613_1_1266 (ec60404_5613_1_3034 i K d B z m)

private theorem ec60404_5613_1_3042 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_739 (ec60404_5613_1_2488 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_739 (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2488 i K d B z m) (ec60404_5613_1_3036 i K d B z m)

private theorem ec60404_5613_1_3043 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2161 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_739) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_739 (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2488 i K d B z m) (ec60404_5613_1_3036 i K d B z m)

private theorem ec60404_5613_1_3044 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2161 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_739) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_739 (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2488 i K d B z m) (ec60404_5613_1_3036 i K d B z m)

private theorem ec60404_5613_1_3046 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2121 i d z m (ec60404_5613_1_2067 z m)) ec60404_5613_1_1501 → @Eq Real (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2121 i d z m (ec60404_5613_1_2067 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1232 ec60404_5613_1_1501) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2121 i d z m (ec60404_5613_1_2067 z m)) ec60404_5613_1_1232 ec60404_5613_1_1501 (ec60404_5613_1_3044 i K d B z m)

private theorem ec60404_5613_1_3047 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2213 i K d B z m) ec60404_5613_1_1247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2213 i K d B z m)) (Nat.add ec60404_5613_1_1230 ec60404_5613_1_1247) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2213 i K d B z m) ec60404_5613_1_1230 ec60404_5613_1_1247 (ec60404_5613_1_3043 i K d B z m)

private theorem ec60404_5613_1_3048 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2111 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1306 ec60404_5613_1_1294) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2693 i K d B z m (ec60404_5613_1_2827 i K d B z m)

private theorem ec60404_5613_1_3049 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2022 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_712) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_712 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2485 i K d B z m) (ec60404_5613_1_3042 i K d B z m)

private theorem ec60404_5613_1_3050 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_712 (ec60404_5613_1_2485 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_712 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2485 i K d B z m) (ec60404_5613_1_3042 i K d B z m)

private theorem ec60404_5613_1_3051 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2022 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_712) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_712 (ec60404_5613_1_2022 z m) (ec60404_5613_1_2485 i K d B z m) (ec60404_5613_1_3042 i K d B z m)

private theorem ec60404_5613_1_3055 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1306 ec60404_5613_1_1294) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3048 i K d B z m (ec60404_5613_1_2557 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3057 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2022 z m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1228 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_2022 z m) ec60404_5613_1_175 ec60404_5613_1_1228 ec60404_5613_1_1012 (ec60404_5613_1_3049 i K d B z m)

private theorem ec60404_5613_1_3058 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2018 z m) ec60404_5613_1_1006 → @Eq Real (ec60404_5613_1_2018 z m) (ec60404_5613_1_2022 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1227 ec60404_5613_1_1006) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2022 z m) (ec60404_5613_1_2018 z m) ec60404_5613_1_1227 ec60404_5613_1_1006 (ec60404_5613_1_3051 i K d B z m)

private theorem ec60404_5613_1_3059 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2271 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_707) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_707 (ec60404_5613_1_2271 i K d B z m) (ec60404_5613_1_2437 i K d B z m) (ec60404_5613_1_3050 i K d B z m)

private theorem ec60404_5613_1_3060 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_707 (ec60404_5613_1_2437 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_707 (ec60404_5613_1_2271 i K d B z m) (ec60404_5613_1_2437 i K d B z m) (ec60404_5613_1_3050 i K d B z m)

private theorem ec60404_5613_1_3061 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2271 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_707) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_707 (ec60404_5613_1_2271 i K d B z m) (ec60404_5613_1_2437 i K d B z m) (ec60404_5613_1_3050 i K d B z m)

private theorem ec60404_5613_1_3065 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1532) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1532 Bool.false (nat_lit 99) (ec60404_5613_1_3055 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3075 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2213 i K d B z m)) ec60404_5613_1_1490 → @Eq Real (ec60404_5613_1_2271 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2213 i K d B z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1217 ec60404_5613_1_1490) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2575 i K d B z m (ec60404_5613_1_2271 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2213 i K d B z m)) ec60404_5613_1_1217 ec60404_5613_1_1490 (ec60404_5613_1_3059 i K d B z m)

private theorem ec60404_5613_1_3076 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_688 (ec60404_5613_1_2432 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_688 (ec60404_5613_1_2015 z m) (ec60404_5613_1_2432 i K d B z m) (ec60404_5613_1_3060 i K d B z m)

private theorem ec60404_5613_1_3077 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_688) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_688 (ec60404_5613_1_2015 z m) (ec60404_5613_1_2432 i K d B z m) (ec60404_5613_1_3060 i K d B z m)

private theorem ec60404_5613_1_3078 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2015 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_688) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_688 (ec60404_5613_1_2015 z m) (ec60404_5613_1_2432 i K d B z m) (ec60404_5613_1_3060 i K d B z m)

private theorem ec60404_5613_1_3082 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1634 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1534 ec60404_5613_1_1634) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1534 ec60404_5613_1_1634 Bool.false Bool.true (ec60404_5613_1_3065 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3084 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1998 z m) ec60404_5613_1_1317 → @Eq Real (ec60404_5613_1_1998 z m) (ec60404_5613_1_2015 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1215 ec60404_5613_1_1317) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2015 z m) (ec60404_5613_1_1998 z m) ec60404_5613_1_1215 ec60404_5613_1_1317 (ec60404_5613_1_3078 i K d B z m)

private theorem ec60404_5613_1_3085 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m))) (Nat.mul (nat_lit 4) ec60404_5613_1_1186) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (Nat.add ec60404_5613_1_1720 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec60404_5613_1_1186) ec60404_5613_1_1213)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_1720 s → @LE.le Real Real.instLE (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_1720 (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m)) ec60404_5613_1_1213 (Nat.mul (nat_lit 4) ec60404_5613_1_1186) (ec60404_5613_1_3077 i K d B z m)

private theorem ec60404_5613_1_3088 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_676 (ec60404_5613_1_2427 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_676 (ec60404_5613_1_2013 z m) (ec60404_5613_1_2427 i K d B z m) (ec60404_5613_1_3076 i K d B z m)

private theorem ec60404_5613_1_3089 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2013 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_676) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_676 (ec60404_5613_1_2013 z m) (ec60404_5613_1_2427 i K d B z m) (ec60404_5613_1_3076 i K d B z m)

private theorem ec60404_5613_1_3090 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2013 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_676) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_676 (ec60404_5613_1_2013 z m) (ec60404_5613_1_2427 i K d B z m) (ec60404_5613_1_3076 i K d B z m)

private theorem ec60404_5613_1_3094 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2077 z m) ec60404_5613_1_1203 → @Eq Real (ec60404_5613_1_2077 z m) (ec60404_5613_1_2013 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1207 ec60404_5613_1_1203) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2013 z m) (ec60404_5613_1_2077 z m) ec60404_5613_1_1207 ec60404_5613_1_1203 (ec60404_5613_1_3090 i K d B z m)

private theorem ec60404_5613_1_3095 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2077 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_642) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_642 (ec60404_5613_1_2077 z m) (ec60404_5613_1_2402 i K d B z m) (ec60404_5613_1_3088 i K d B z m)

private theorem ec60404_5613_1_3096 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_642 (ec60404_5613_1_2402 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_642 (ec60404_5613_1_2077 z m) (ec60404_5613_1_2402 i K d B z m) (ec60404_5613_1_3088 i K d B z m)

private theorem ec60404_5613_1_3097 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2077 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_642) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_642 (ec60404_5613_1_2077 z m) (ec60404_5613_1_2402 i K d B z m) (ec60404_5613_1_3088 i K d B z m)

private theorem ec60404_5613_1_3100 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2271 i K d B z m) ec60404_5613_1_1216 → @LT.lt Real Real.instLT (ec60404_5613_1_2077 z m) (ec60404_5613_1_2271 i K d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1201 ec60404_5613_1_1216) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_2077 z m) (ec60404_5613_1_2271 i K d B z m) ec60404_5613_1_1201 ec60404_5613_1_1216 (ec60404_5613_1_3095 i K d B z m)

private theorem ec60404_5613_1_3101 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2029 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_628) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_628 (ec60404_5613_1_2029 z m) (ec60404_5613_1_2396 i K d B z m) (ec60404_5613_1_3096 i K d B z m)

private theorem ec60404_5613_1_3102 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2029 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_628) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_628 (ec60404_5613_1_2029 z m) (ec60404_5613_1_2396 i K d B z m) (ec60404_5613_1_3096 i K d B z m)

private theorem ec60404_5613_1_3103 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_628 (ec60404_5613_1_2396 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_628 (ec60404_5613_1_2029 z m) (ec60404_5613_1_2396 i K d B z m) (ec60404_5613_1_3096 i K d B z m)

private theorem ec60404_5613_1_3106 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m))) (Nat.mul (nat_lit 4) ec60404_5613_1_1186) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_2029 z m) ec60404_5613_1_1186 (nat_lit 4) (ec60404_5613_1_3101 i K d B z m)

private theorem ec60404_5613_1_3108 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2017 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_621) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_621 (ec60404_5613_1_2017 m) (ec60404_5613_1_2391 i K d B z m) (ec60404_5613_1_3103 i K d B z m)

private theorem ec60404_5613_1_3109 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2017 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_621) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_621 (ec60404_5613_1_2017 m) (ec60404_5613_1_2391 i K d B z m) (ec60404_5613_1_3103 i K d B z m)

private theorem ec60404_5613_1_3110 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_621 (ec60404_5613_1_2391 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_621 (ec60404_5613_1_2017 m) (ec60404_5613_1_2391 i K d B z m) (ec60404_5613_1_3103 i K d B z m)

private theorem ec60404_5613_1_3116 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_2017 m))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1176) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_2017 m) ec60404_5613_1_1176 (nat_lit 65536) (ec60404_5613_1_3108 i K d B z m)

private theorem ec60404_5613_1_3117 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_609 (ec60404_5613_1_2385 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_609 (ec60404_5613_1_1975 m) (ec60404_5613_1_2385 i K d B z m) (ec60404_5613_1_3110 i K d B z m)

private theorem ec60404_5613_1_3118 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1975 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_609) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_609 (ec60404_5613_1_1975 m) (ec60404_5613_1_2385 i K d B z m) (ec60404_5613_1_3110 i K d B z m)

private theorem ec60404_5613_1_3119 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1975 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_609) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_609 (ec60404_5613_1_1975 m) (ec60404_5613_1_2385 i K d B z m) (ec60404_5613_1_3110 i K d B z m)

private theorem ec60404_5613_1_3122 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2021 m) ec60404_5613_1_1397 → @LT.lt Real Real.instLT (ec60404_5613_1_2063 m) (ec60404_5613_1_2021 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1187 ec60404_5613_1_1397) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_2063 m) (ec60404_5613_1_2021 m) ec60404_5613_1_1187 ec60404_5613_1_1397 (ec60404_5613_1_3116 i K d B z m)

private theorem ec60404_5613_1_3123 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2096 d z m))) (Nat.add ec60404_5613_1_1261 ec60404_5613_1_1306) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3015 i K d B z m (ec60404_5613_1_2673 i K d B z m)

private theorem ec60404_5613_1_3124 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1975 m))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1168) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_1975 m) ec60404_5613_1_1168 (nat_lit 65536) (ec60404_5613_1_3118 i K d B z m)

private theorem ec60404_5613_1_3125 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1975 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1166 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_1975 m) ec60404_5613_1_175 ec60404_5613_1_1166 ec60404_5613_1_1012 (ec60404_5613_1_3119 i K d B z m)

private theorem ec60404_5613_1_3126 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_579) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_579 ec60404_5613_1_486 (ec60404_5613_1_2382 i K d B z m) (ec60404_5613_1_3117 i K d B z m)

private theorem ec60404_5613_1_3127 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_486) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_579) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_579 ec60404_5613_1_486 (ec60404_5613_1_2382 i K d B z m) (ec60404_5613_1_3117 i K d B z m)

private theorem ec60404_5613_1_3128 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_579 (ec60404_5613_1_2382 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_579 ec60404_5613_1_486 (ec60404_5613_1_2382 i K d B z m) (ec60404_5613_1_3117 i K d B z m)

private theorem ec60404_5613_1_3130 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2216 i K d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1299 ec60404_5613_1_1266) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2775 i K d B z m (ec60404_5613_1_2941 i K d B z m)

private theorem ec60404_5613_1_3132 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2170 i d z m) ec60404_5613_1_1057 → @Eq Real (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2178 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1522 ec60404_5613_1_1057) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2178 i d z m) (ec60404_5613_1_2170 i d z m) ec60404_5613_1_1522 ec60404_5613_1_1057 (ec60404_5613_1_3123 i K d B z m)

private theorem ec60404_5613_1_3133 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1981 m) ec60404_5613_1_1394 → @LT.lt Real Real.instLT (ec60404_5613_1_2020 m) (ec60404_5613_1_1981 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1175 ec60404_5613_1_1394) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_2020 m) (ec60404_5613_1_1981 m) ec60404_5613_1_1175 ec60404_5613_1_1394 (ec60404_5613_1_3124 i K d B z m)

private theorem ec60404_5613_1_3134 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_481 ec60404_5613_1_1045 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_486 ec60404_5613_1_481) (Nat.add ec60404_5613_1_1162 ec60404_5613_1_1045) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m ec60404_5613_1_486 ec60404_5613_1_481 ec60404_5613_1_1162 ec60404_5613_1_1045 (ec60404_5613_1_3126 i K d B z m)

private theorem ec60404_5613_1_3136 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1946 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_561) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_561 (ec60404_5613_1_1946 m) (ec60404_5613_1_2377 i K d B z m) (ec60404_5613_1_3128 i K d B z m)

private theorem ec60404_5613_1_3137 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1946 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_561) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_561 (ec60404_5613_1_1946 m) (ec60404_5613_1_2377 i K d B z m) (ec60404_5613_1_3128 i K d B z m)

private theorem ec60404_5613_1_3138 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_561 (ec60404_5613_1_2377 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_561 (ec60404_5613_1_1946 m) (ec60404_5613_1_2377 i K d B z m) (ec60404_5613_1_3128 i K d B z m)

private theorem ec60404_5613_1_3151 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1151 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_1946 m) ec60404_5613_1_175 ec60404_5613_1_1151 ec60404_5613_1_1012 (ec60404_5613_1_3137 i K d B z m)

private theorem ec60404_5613_1_3152 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_486) ec60404_5613_1_1161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_486)) (Nat.add ec60404_5613_1_1153 ec60404_5613_1_1161) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2580 i K d B z m ec60404_5613_1_486 ec60404_5613_1_1153 ec60404_5613_1_1161 (ec60404_5613_1_3136 i K d B z m)

private theorem ec60404_5613_1_3153 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1940 m)) ec60404_5613_1_1102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) (ec60404_5613_1_1940 m))) (Nat.add ec60404_5613_1_1153 ec60404_5613_1_1102) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2580 i K d B z m (ec60404_5613_1_1940 m) ec60404_5613_1_1153 ec60404_5613_1_1102 (ec60404_5613_1_3136 i K d B z m)

private theorem ec60404_5613_1_3154 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1985 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_556) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_556 (ec60404_5613_1_1985 m) (ec60404_5613_1_2367 i K d B z m) (ec60404_5613_1_3138 i K d B z m)

private theorem ec60404_5613_1_3155 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1985 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_556) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_556 (ec60404_5613_1_1985 m) (ec60404_5613_1_2367 i K d B z m) (ec60404_5613_1_3138 i K d B z m)

private theorem ec60404_5613_1_3156 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_556 (ec60404_5613_1_2367 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_556 (ec60404_5613_1_1985 m) (ec60404_5613_1_2367 i K d B z m) (ec60404_5613_1_3138 i K d B z m)

private theorem ec60404_5613_1_3158 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1998 z m) (ec60404_5613_1_2015 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1215 ec60404_5613_1_1317) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3084 i K d B z m (ec60404_5613_1_2562 i K d B z m ec60404_5613_1_945 (ec60404_5613_1_1998 z m) (ec60404_5613_1_2553 i K d B z m) (ec60404_5613_1_2631 i K d B z m))

private theorem ec60404_5613_1_3160 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1215 ec60404_5613_1_1317) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3158 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_1749 z) (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_1998 z m) (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_1998 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2015 z m)) (ec60404_5613_1_1945 m))

private theorem ec60404_5613_1_3162 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1985 m))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1144) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_1985 m) ec60404_5613_1_1144 (nat_lit 65536) (ec60404_5613_1_3154 i K d B z m)

private theorem ec60404_5613_1_3163 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1796 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_537) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_537 (ec60404_5613_1_1796 z) (ec60404_5613_1_2364 i K d B z m) (ec60404_5613_1_3156 i K d B z m)

private theorem ec60404_5613_1_3164 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1796 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_537) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_537 (ec60404_5613_1_1796 z) (ec60404_5613_1_2364 i K d B z m) (ec60404_5613_1_3156 i K d B z m)

private theorem ec60404_5613_1_3165 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_537 (ec60404_5613_1_2364 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_537 (ec60404_5613_1_1796 z) (ec60404_5613_1_2364 i K d B z m) (ec60404_5613_1_3156 i K d B z m)

private theorem ec60404_5613_1_3167 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2067 z m) (ec60404_5613_1_2023 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1264 ec60404_5613_1_1297) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2986 i K d B z m (ec60404_5613_1_2795 i K d B z m)

private theorem ec60404_5613_1_3168 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1264 ec60404_5613_1_1297) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3167 i K d B z m (ec60404_5613_1_2032 z m).2

private theorem ec60404_5613_1_3169 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1512) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1512 Bool.false (nat_lit 99) (ec60404_5613_1_3160 i K d B z m)

private theorem ec60404_5613_1_3170 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1990 m) ec60404_5613_1_1380 → @LT.lt Real Real.instLT (ec60404_5613_1_2027 m) (ec60404_5613_1_1990 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1158 ec60404_5613_1_1380) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_2027 m) (ec60404_5613_1_1990 m) ec60404_5613_1_1158 ec60404_5613_1_1380 (ec60404_5613_1_3162 i K d B z m)

private theorem ec60404_5613_1_3171 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1796 z))) ec60404_5613_1_1135 :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2571 i K d B z m (ec60404_5613_1_1796 z) ec60404_5613_1_1135 (ec60404_5613_1_3163 i K d B z m)

private theorem ec60404_5613_1_3172 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1796 z))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1136) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_1796 z) ec60404_5613_1_1136 (nat_lit 65536) (ec60404_5613_1_3164 i K d B z m)

private theorem ec60404_5613_1_3174 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1515) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1515 Bool.false (nat_lit 99) (ec60404_5613_1_3168 i K d B z m)

private theorem ec60404_5613_1_3175 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1517 ec60404_5613_1_1428) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1517 ec60404_5613_1_1428 Bool.false Bool.false (ec60404_5613_1_3169 i K d B z m)

private theorem ec60404_5613_1_3176 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1983 i K d B z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_523) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_523 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2353 i d B z m) (ec60404_5613_1_3165 i K d B z m)

private theorem ec60404_5613_1_3177 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_523 (ec60404_5613_1_2353 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_523 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2353 i d B z m) (ec60404_5613_1_3165 i K d B z m)

private theorem ec60404_5613_1_3178 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1983 i K d B z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_523) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_523 (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2353 i d B z m) (ec60404_5613_1_3165 i K d B z m)

private theorem ec60404_5613_1_3185 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1299 ec60404_5613_1_1266) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3130 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec60404_5613_1_2203 i d B z m) ec60404_5613_1_127 (ec60404_5613_1_52 K) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2216 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2211 i d B z m) (ec60404_5613_1_2203 i d B z m) (ec60404_5613_1_2211 i d B z m) (ec60404_5613_1_2209 i d B z m ec60404_5613_1_127 (ec60404_5613_1_2211 i d B z m) ec60404_5613_1_127 (ec60404_5613_1_2211 i d B z m) (ec60404_5613_1_2208 i d B z m) ec60404_5613_1_131 (ec60404_5613_1_2222 i d B z m)) (ec60404_5613_1_2208 i d B z m)) (ec60404_5613_1_2554 i K d B z m) (ec60404_5613_1_2603 i d hi B z m) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules K).2 (ec60404_5613_1_1910 K hk)))

private theorem ec60404_5613_1_3186 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1813 z) ec60404_5613_1_1074 → @Eq Real (ec60404_5613_1_1813 z) (ec60404_5613_1_1814 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1135 ec60404_5613_1_1074) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_1814 z) (ec60404_5613_1_1813 z) ec60404_5613_1_1135 ec60404_5613_1_1074 (ec60404_5613_1_3171 i K d B z m)

private theorem ec60404_5613_1_3187 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1800 z) ec60404_5613_1_1382 → @LT.lt Real Real.instLT (ec60404_5613_1_1829 z) (ec60404_5613_1_1800 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1143 ec60404_5613_1_1382) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_1829 z) (ec60404_5613_1_1800 z) ec60404_5613_1_1143 ec60404_5613_1_1382 (ec60404_5613_1_3172 i K d B z m)

private theorem ec60404_5613_1_3188 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1520 ec60404_5613_1_1546) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1520 ec60404_5613_1_1546 Bool.false Bool.false (ec60404_5613_1_3174 i K d B z m)

private theorem ec60404_5613_1_3190 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2017 m) ec60404_5613_1_1173 → @LT.lt Real Real.instLT (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2017 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1127 ec60404_5613_1_1173) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2017 m) ec60404_5613_1_1127 ec60404_5613_1_1173 (ec60404_5613_1_3176 i K d B z m)

private theorem ec60404_5613_1_3191 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2220 i K d B z m)) (Nat.add ec60404_5613_1_1271 ec60404_5613_1_1281) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2933 i K d B z m (ec60404_5613_1_2879 i K d B z m)

private theorem ec60404_5613_1_3193 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1763 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_511) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_511 (ec60404_5613_1_1763 z) (ec60404_5613_1_2348 i d B z m) (ec60404_5613_1_3177 i K d B z m)

private theorem ec60404_5613_1_3194 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1763 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_511) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_511 (ec60404_5613_1_1763 z) (ec60404_5613_1_2348 i d B z m) (ec60404_5613_1_3177 i K d B z m)

private theorem ec60404_5613_1_3195 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_511 (ec60404_5613_1_2348 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_511 (ec60404_5613_1_1763 z) (ec60404_5613_1_2348 i d B z m) (ec60404_5613_1_3177 i K d B z m)

private theorem ec60404_5613_1_3198 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1521) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1521 Bool.false (nat_lit 199) (ec60404_5613_1_3185 i K d hi hk B z m)

private theorem ec60404_5613_1_3199 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_1763 z))) (Nat.mul (nat_lit 1048576) ec60404_5613_1_1117) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_1763 z) ec60404_5613_1_1117 (nat_lit 1048576) (ec60404_5613_1_3194 i K d B z m)

private theorem ec60404_5613_1_3200 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1763 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1115 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_1763 z) ec60404_5613_1_175 ec60404_5613_1_1115 ec60404_5613_1_1012 (ec60404_5613_1_3193 i K d B z m)

private theorem ec60404_5613_1_3201 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2111 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1291 ec60404_5613_1_1259) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2849 i K d B z m (ec60404_5613_1_2995 i K d B z m)

private theorem ec60404_5613_1_3202 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1291 ec60404_5613_1_1259) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3201 i K d B z m (ec60404_5613_1_2117 i d z m)

private theorem ec60404_5613_1_3203 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1943 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_472) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_472 (ec60404_5613_1_1943 m) (ec60404_5613_1_2345 i d B z m) (ec60404_5613_1_3195 i K d B z m)

private theorem ec60404_5613_1_3204 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1943 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_472) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_472 (ec60404_5613_1_1943 m) (ec60404_5613_1_2345 i d B z m) (ec60404_5613_1_3195 i K d B z m)

private theorem ec60404_5613_1_3205 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_472 (ec60404_5613_1_2345 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_472 (ec60404_5613_1_1943 m) (ec60404_5613_1_2345 i d B z m) (ec60404_5613_1_3195 i K d B z m)

private theorem ec60404_5613_1_3206 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1464 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1525 ec60404_5613_1_1464) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1525 ec60404_5613_1_1464 Bool.false Bool.false (ec60404_5613_1_3198 i K d hi hk B z m)

private theorem ec60404_5613_1_3207 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1983 i K d B z) ec60404_5613_1_1125 → @LE.le Real Real.instLE (ec60404_5613_1_1794 z) (ec60404_5613_1_1983 i K d B z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1131 ec60404_5613_1_1125) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2572 i K d B z m (ec60404_5613_1_1794 z) (ec60404_5613_1_1983 i K d B z) ec60404_5613_1_1131 ec60404_5613_1_1125 (ec60404_5613_1_3199 i K d B z m)

private theorem ec60404_5613_1_3208 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1508) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1508 Bool.false (nat_lit 99) (ec60404_5613_1_3202 i K d B z m)

private theorem ec60404_5613_1_3209 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1943 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1103 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_1943 m) ec60404_5613_1_175 ec60404_5613_1_1103 ec60404_5613_1_1012 (ec60404_5613_1_3204 i K d B z m)

private theorem ec60404_5613_1_3210 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1940 m) ec60404_5613_1_1100 → @Eq Real (ec60404_5613_1_1940 m) (ec60404_5613_1_1943 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1105 ec60404_5613_1_1100) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_1943 m) (ec60404_5613_1_1940 m) ec60404_5613_1_1105 ec60404_5613_1_1100 (ec60404_5613_1_3203 i K d B z m)

private theorem ec60404_5613_1_3211 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1940 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_438) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_438 (ec60404_5613_1_1940 m) (ec60404_5613_1_2337 i d B z m) (ec60404_5613_1_3205 i K d B z m)

private theorem ec60404_5613_1_3212 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1940 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_438) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_438 (ec60404_5613_1_1940 m) (ec60404_5613_1_2337 i d B z m) (ec60404_5613_1_3205 i K d B z m)

private theorem ec60404_5613_1_3213 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_438 (ec60404_5613_1_2337 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_438 (ec60404_5613_1_1940 m) (ec60404_5613_1_2337 i d B z m) (ec60404_5613_1_3205 i K d B z m)

private theorem ec60404_5613_1_3214 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1636 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1514 ec60404_5613_1_1636) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1514 ec60404_5613_1_1636 Bool.false Bool.false (ec60404_5613_1_3208 i K d B z m)

private theorem ec60404_5613_1_3215 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1802 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_425) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_425 (ec60404_5613_1_1802 z) (ec60404_5613_1_2331 i d B z m) (ec60404_5613_1_3213 i K d B z m)

private theorem ec60404_5613_1_3216 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1802 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_425) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_425 (ec60404_5613_1_1802 z) (ec60404_5613_1_2331 i d B z m) (ec60404_5613_1_3213 i K d B z m)

private theorem ec60404_5613_1_3217 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_425 (ec60404_5613_1_2331 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_425 (ec60404_5613_1_1802 z) (ec60404_5613_1_2331 i d B z m) (ec60404_5613_1_3213 i K d B z m)

private theorem ec60404_5613_1_3224 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_5613_1_1802 z))) (Nat.mul (nat_lit 65536) ec60404_5613_1_1091) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_1802 z) ec60404_5613_1_1091 (nat_lit 65536) (ec60404_5613_1_3215 i K d B z m)

private theorem ec60404_5613_1_3225 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_405 (ec60404_5613_1_2286 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_405 (ec60404_5613_1_1752 z) (ec60404_5613_1_2286 i d B z m) (ec60404_5613_1_3217 i K d B z m)

private theorem ec60404_5613_1_3226 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_405) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_405 (ec60404_5613_1_1752 z) (ec60404_5613_1_2286 i d B z m) (ec60404_5613_1_3217 i K d B z m)

private theorem ec60404_5613_1_3227 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1752 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_405) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_405 (ec60404_5613_1_1752 z) (ec60404_5613_1_2286 i d B z m) (ec60404_5613_1_3217 i K d B z m)

private theorem ec60404_5613_1_3230 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1801 z) ec60404_5613_1_1367 → @LT.lt Real Real.instLT (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1095 ec60404_5613_1_1367) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) ec60404_5613_1_1095 ec60404_5613_1_1367 (ec60404_5613_1_3224 i K d B z m)

private theorem ec60404_5613_1_3231 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54) (ec60404_5613_1_1752 z))) (Nat.mul (nat_lit 54) ec60404_5613_1_1085) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_1752 z) ec60404_5613_1_1085 (nat_lit 54) (ec60404_5613_1_3227 i K d B z m)

private theorem ec60404_5613_1_3232 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_175 ec60404_5613_1_1012 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1082 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2569 i K d B z m (ec60404_5613_1_1752 z) ec60404_5613_1_175 ec60404_5613_1_1082 ec60404_5613_1_1012 (ec60404_5613_1_3226 i K d B z m)

private theorem ec60404_5613_1_3235 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_1813 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_382) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_382 (ec60404_5613_1_1813 z) (ec60404_5613_1_2272 i d B z m) (ec60404_5613_1_3225 i K d B z m)

private theorem ec60404_5613_1_3236 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1813 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_382) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_382 (ec60404_5613_1_1813 z) (ec60404_5613_1_2272 i d B z m) (ec60404_5613_1_3225 i K d B z m)

private theorem ec60404_5613_1_3237 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_382 (ec60404_5613_1_2272 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_382 (ec60404_5613_1_1813 z) (ec60404_5613_1_2272 i d B z m) (ec60404_5613_1_3225 i K d B z m)

private theorem ec60404_5613_1_3248 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1796 z) ec60404_5613_1_1135 → @Eq Real (ec60404_5613_1_1796 z) (ec60404_5613_1_1807 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1090 ec60404_5613_1_1135) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_1807 z) (ec60404_5613_1_1796 z) ec60404_5613_1_1090 ec60404_5613_1_1135 (ec60404_5613_1_3231 i K d B z m)

private theorem ec60404_5613_1_3252 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2028 m)) ec60404_5613_1_1330 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1813 z) (ec60404_5613_1_2028 m))) (Nat.add ec60404_5613_1_1075 ec60404_5613_1_1330) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2576 i K d B z m (ec60404_5613_1_1813 z) (ec60404_5613_1_2028 m) ec60404_5613_1_1075 ec60404_5613_1_1330 (ec60404_5613_1_3236 i K d B z m)

private theorem ec60404_5613_1_3253 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_55 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_354) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_354 (ec60404_5613_1_55 B) (ec60404_5613_1_2266 i d B z m) (ec60404_5613_1_3237 i K d B z m)

private theorem ec60404_5613_1_3254 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_354 (ec60404_5613_1_2266 i d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_354 (ec60404_5613_1_55 B) (ec60404_5613_1_2266 i d B z m) (ec60404_5613_1_3237 i K d B z m)

private theorem ec60404_5613_1_3255 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_55 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_354) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_354 (ec60404_5613_1_55 B) (ec60404_5613_1_2266 i d B z m) (ec60404_5613_1_3237 i K d B z m)

private theorem ec60404_5613_1_3267 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_273 (ec60404_5613_1_2159 B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_273 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2159 B z m) (ec60404_5613_1_3254 i K d B z m)

private theorem ec60404_5613_1_3268 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2170 i d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_273) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_273 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2159 B z m) (ec60404_5613_1_3254 i K d B z m)

private theorem ec60404_5613_1_3269 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2170 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_273) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_273 (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2159 B z m) (ec60404_5613_1_3254 i K d B z m)

private theorem ec60404_5613_1_3273 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_211) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_211 B (ec60404_5613_1_2150 z m) (ec60404_5613_1_3267 i K d B z m)

private theorem ec60404_5613_1_3274 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_211 (ec60404_5613_1_2150 z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_211 B (ec60404_5613_1_2150 z m) (ec60404_5613_1_3267 i K d B z m)

private theorem ec60404_5613_1_3275 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_211) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_211 B (ec60404_5613_1_2150 z m) (ec60404_5613_1_3267 i K d B z m)

private theorem ec60404_5613_1_3276 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_55 B)) ec60404_5613_1_1064 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_55 B))) (Nat.add ec60404_5613_1_1059 ec60404_5613_1_1064) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2576 i K d B z m (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_55 B) ec60404_5613_1_1059 ec60404_5613_1_1064 (ec60404_5613_1_3269 i K d B z m)

private theorem ec60404_5613_1_3278 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2067 z m)) (Nat.add ec60404_5613_1_1259 ec60404_5613_1_1262) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3014 i K d B z m (ec60404_5613_1_2973 i K d B z m)

private theorem ec60404_5613_1_3280 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1813 z) (ec60404_5613_1_2028 m))) (Nat.add ec60404_5613_1_1075 ec60404_5613_1_1330) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3252 i K d B z m (ec60404_5613_1_2563 i K d B z m ec60404_5613_1_977 (ec60404_5613_1_2028 m) (ec60404_5613_1_2560 i K d B z m) (ec60404_5613_1_2566 i K d B z m))

private theorem ec60404_5613_1_3282 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_55 B) ec60404_5613_1_1063 → @Eq Real (ec60404_5613_1_55 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1043 ec60404_5613_1_1063) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m B (ec60404_5613_1_55 B) ec60404_5613_1_1043 ec60404_5613_1_1063 (ec60404_5613_1_3273 i K d B z m)

private theorem ec60404_5613_1_3283 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_445) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_135) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_135 ec60404_5613_1_445 (ec60404_5613_1_2120 z m) (ec60404_5613_1_3274 i K d B z m)

private theorem ec60404_5613_1_3284 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_135 (ec60404_5613_1_2120 z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_135 ec60404_5613_1_445 (ec60404_5613_1_2120 z m) (ec60404_5613_1_3274 i K d B z m)

private theorem ec60404_5613_1_3285 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_135) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_135 ec60404_5613_1_445 (ec60404_5613_1_2120 z m) (ec60404_5613_1_3274 i K d B z m)

private theorem ec60404_5613_1_3287 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2047 z m) ec60404_5613_1_1303 → @Eq Real (ec60404_5613_1_2047 z m) (ec60404_5613_1_2078 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1488 ec60404_5613_1_1303) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2078 z m) (ec60404_5613_1_2047 z m) ec60404_5613_1_1488 ec60404_5613_1_1303 (ec60404_5613_1_3280 i K d B z m)

private theorem ec60404_5613_1_3288 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2213 i K d B z m) (ec60404_5613_1_2216 i K d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1248 ec60404_5613_1_1266) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3041 i K d B z m (ec60404_5613_1_2941 i K d B z m)

private theorem ec60404_5613_1_3289 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_5613_1_445)) (Nat.mul (nat_lit 100) ec60404_5613_1_1035) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m ec60404_5613_1_445 ec60404_5613_1_1035 (nat_lit 100) (ec60404_5613_1_3283 i K d B z m)

private theorem ec60404_5613_1_3290 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_5613_1_445) (Nat.mul (nat_lit 1) ec60404_5613_1_1032) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2567 i K d B z m ec60404_5613_1_445 ec60404_5613_1_1032 (nat_lit 1) (ec60404_5613_1_3285 i K d B z m)

private theorem ec60404_5613_1_3291 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1248 ec60404_5613_1_1266) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3288 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_5613_1_2186 i d B z m) K).2.2.1

private theorem ec60404_5613_1_3292 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_62) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_62 ec60404_5613_1_170 (ec60404_5613_1_2082 z m) (ec60404_5613_1_3284 i K d B z m)

private theorem ec60404_5613_1_3293 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_62) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_62 ec60404_5613_1_170 (ec60404_5613_1_2082 z m) (ec60404_5613_1_3284 i K d B z m)

private theorem ec60404_5613_1_3294 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_62 (ec60404_5613_1_2082 z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_62 ec60404_5613_1_170 (ec60404_5613_1_2082 z m) (ec60404_5613_1_3284 i K d B z m)

private theorem ec60404_5613_1_3296 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_173 ec60404_5613_1_1008 → @LT.lt Real Real.instLT ec60404_5613_1_482 ec60404_5613_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1046 ec60404_5613_1_1008) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m ec60404_5613_1_482 ec60404_5613_1_173 ec60404_5613_1_1046 ec60404_5613_1_1008 (ec60404_5613_1_3289 i K d B z m)

private theorem ec60404_5613_1_3297 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1497) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1497 Bool.false (nat_lit 99) (ec60404_5613_1_3291 i K d B z m)

private theorem ec60404_5613_1_3298 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_684 ec60404_5613_1_1406 → @LT.lt Real Real.instLT ec60404_5613_1_170 ec60404_5613_1_684 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1021 ec60404_5613_1_1406) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m ec60404_5613_1_170 ec60404_5613_1_684 ec60404_5613_1_1021 ec60404_5613_1_1406 (ec60404_5613_1_3292 i K d B z m)

private theorem ec60404_5613_1_3299 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_125 i) ec60404_5613_1_1313 → @LE.le Real Real.instLE ec60404_5613_1_170 (ec60404_5613_1_125 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1021 ec60404_5613_1_1313) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2572 i K d B z m ec60404_5613_1_170 (ec60404_5613_1_125 i) ec60404_5613_1_1021 ec60404_5613_1_1313 (ec60404_5613_1_3292 i K d B z m)

private theorem ec60404_5613_1_3300 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (ec60404_5613_1_2018 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 ec60404_5613_1_14) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m ec60404_5613_1_14 (ec60404_5613_1_2018 z m) ec60404_5613_1_279 (ec60404_5613_1_3294 i K d B z m)

private theorem ec60404_5613_1_3301 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2018 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 ec60404_5613_1_14) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m ec60404_5613_1_14 (ec60404_5613_1_2018 z m) ec60404_5613_1_279 (ec60404_5613_1_3294 i K d B z m)

private theorem ec60404_5613_1_3302 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m) ec60404_5613_1_14 ec60404_5613_1_279 :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2565 i K d B z m ec60404_5613_1_14 (ec60404_5613_1_2018 z m) ec60404_5613_1_279 (ec60404_5613_1_3294 i K d B z m)

private theorem ec60404_5613_1_3305 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_1022) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_170 (nat_lit 0) ec60404_5613_1_1022 (ec60404_5613_1_2570 i K d B z m) (ec60404_5613_1_3293 i K d B z m)

private theorem ec60404_5613_1_3306 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_1022) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3305 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_5613_1_3307 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_991 (nat_lit 1)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2562 i K d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198614452666014365414300029997433841987532934065834793393200)) (ec60404_5613_1_3302 i K d B z m)

private theorem ec60404_5613_1_3308 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_991 (nat_lit 1)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2563 i K d B z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198614452666014365414300029997433841987532934065834793393200)) (ec60404_5613_1_3302 i K d B z m)

private theorem ec60404_5613_1_3309 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_5613_1_2018 z m))) (Nat.mul (nat_lit 2) ec60404_5613_1_1014) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m (ec60404_5613_1_2018 z m) ec60404_5613_1_1014 (nat_lit 2) (ec60404_5613_1_3301 i K d B z m)

private theorem ec60404_5613_1_3311 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 2576980377799)) ec60404_5613_1_1030) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1030 Bool.false (nat_lit 2576980377799) (ec60404_5613_1_3306 i K d B z m)

private theorem ec60404_5613_1_3312 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_5613_1_127) (Nat.mul (nat_lit 70) ec60404_5613_1_1003) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2579 i K d B z m (nat_lit 70) (ec60404_5613_1_3307 i K d B z m)

private theorem ec60404_5613_1_3313 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_5613_1_127) (Nat.mul (nat_lit 1048576) ec60404_5613_1_1003) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2579 i K d B z m (nat_lit 1048576) (ec60404_5613_1_3307 i K d B z m)

private theorem ec60404_5613_1_3314 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_5613_1_127)) (Nat.mul (nat_lit 18446744073709551616) ec60404_5613_1_1001) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2568 i K d B z m ec60404_5613_1_127 ec60404_5613_1_1001 (nat_lit 18446744073709551616) (ec60404_5613_1_3308 i K d B z m)

private theorem ec60404_5613_1_3315 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) B ec60404_5613_1_1044 → @LE.le Real Real.instLE ec60404_5613_1_127 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1001 ec60404_5613_1_1044) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2572 i K d B z m ec60404_5613_1_127 B ec60404_5613_1_1001 ec60404_5613_1_1044 (ec60404_5613_1_3308 i K d B z m)

private theorem ec60404_5613_1_3316 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2059 d z m) ec60404_5613_1_1311 → @LE.le Real Real.instLE (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1026 ec60404_5613_1_1311) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2572 i K d B z m (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) ec60404_5613_1_1026 ec60404_5613_1_1311 (ec60404_5613_1_3309 i K d B z m)

private theorem ec60404_5613_1_3317 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2229 i K d B z m) (ec60404_5613_1_2015 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1286 ec60404_5613_1_1213) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2921 i K d B z m (ec60404_5613_1_3077 i K d B z m)

private theorem ec60404_5613_1_3318 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1601 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1052 ec60404_5613_1_1601) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1052 ec60404_5613_1_1601 Bool.false Bool.true (ec60404_5613_1_3311 i K d B z m)

private theorem ec60404_5613_1_3319 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_1003) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_1003 (ec60404_5613_1_2570 i K d B z m) (ec60404_5613_1_3307 i K d B z m)

private theorem ec60404_5613_1_3320 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add (nat_lit 0) ec60404_5613_1_1003) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3319 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec60404_5613_1_3321 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1802 z) ec60404_5613_1_1092 → @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1010 ec60404_5613_1_1092) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2574 i K d B z m ec60404_5613_1_180 (ec60404_5613_1_1802 z) ec60404_5613_1_1010 ec60404_5613_1_1092 (ec60404_5613_1_3314 i K d B z m)

private theorem ec60404_5613_1_3322 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 49653613166503591307815581519760946238005707824823145595079)) ec60404_5613_1_1013) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1013 Bool.true (nat_lit 49653613166503591307815581519760946238005707824823145595079) (ec60404_5613_1_3320 i K d B z m)

private theorem ec60404_5613_1_3328 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2213 i K d B z m)) (Nat.add ec60404_5613_1_1230 ec60404_5613_1_1247) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3047 i K d B z m (ec60404_5613_1_3035 i K d B z m)

private theorem ec60404_5613_1_3340 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE ec60404_5613_1_170 (ec60404_5613_1_125 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1021 ec60404_5613_1_1313) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3299 i K d B z m (ec60404_5613_1_2562 i K d B z m ec60404_5613_1_939 (ec60404_5613_1_125 i) (ec60404_5613_1_2552 i K d B z m) (ec60404_5613_1_2642 i K d B z m))

private theorem ec60404_5613_1_3341 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1021 ec60404_5613_1_1313) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3340 i K d B z m (ec60404_5613_1_1925 i hi)

private theorem ec60404_5613_1_3343 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2013 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_2003 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1252 ec60404_5613_1_1209) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3039 i K d B z m (ec60404_5613_1_3089 i K d B z m)

private theorem ec60404_5613_1_3344 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1252 ec60404_5613_1_1209) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3343 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec60404_5613_1_2003 z m))

private theorem ec60404_5613_1_3345 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1461) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1461 Bool.false (nat_lit 199) (ec60404_5613_1_3341 i K d hi B z m)

private theorem ec60404_5613_1_3346 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1481) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1481 Bool.false (nat_lit 99) (ec60404_5613_1_3344 i K d B z m)

private theorem ec60404_5613_1_3347 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2003 z m) (ec60404_5613_1_2029 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1253 ec60404_5613_1_1184) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3029 i K d B z m (ec60404_5613_1_3102 i K d B z m)

private theorem ec60404_5613_1_3348 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1253 ec60404_5613_1_1184) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3347 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_1762 z) (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_2003 z m) (ec60404_5613_1_2029 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2003 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2029 z m)) (ec60404_5613_1_1945 m))

private theorem ec60404_5613_1_3349 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1663 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1466 ec60404_5613_1_1663) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1466 ec60404_5613_1_1663 Bool.false Bool.false (ec60404_5613_1_3345 i K d hi B z m)

private theorem ec60404_5613_1_3351 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1486 ec60404_5613_1_1503) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1486 ec60404_5613_1_1503 Bool.false Bool.false (ec60404_5613_1_3346 i K d B z m)

private theorem ec60404_5613_1_3352 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1472) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1472 Bool.false (nat_lit 99) (ec60404_5613_1_3348 i K d B z m)

private theorem ec60404_5613_1_3361 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2057 z m) (ec60404_5613_1_2059 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1026 ec60404_5613_1_1311) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3316 i K d B z m (ec60404_5613_1_2562 i K d B z m ec60404_5613_1_927 (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2550 i K d B z m) (ec60404_5613_1_2651 i K d B z m))

private theorem ec60404_5613_1_3362 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2047 z m) (ec60404_5613_1_2078 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1488 ec60404_5613_1_1303) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3287 i K d B z m (ec60404_5613_1_2713 i K d B z m)

private theorem ec60404_5613_1_3364 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1488 ec60404_5613_1_1303) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3362 i K d B z m (ec60404_5613_1_2371 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3365 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1026 ec60404_5613_1_1311) Bool.false :=
  fun (i K d : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3361 i K d B z m (ec60404_5613_1_2582 i K d hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3366 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 39321599)) ec60404_5613_1_1602) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1602 Bool.false (nat_lit 39321599) (ec60404_5613_1_3364 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3367 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 299)) ec60404_5613_1_1458) Bool.false :=
  fun (i K d : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1458 Bool.false (nat_lit 299) (ec60404_5613_1_3365 i K d hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3368 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1520 ec60404_5613_1_1546) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3188 i K d B z m (ec60404_5613_1_2957 i K d B z m)

private theorem ec60404_5613_1_3369 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2077 z m) (ec60404_5613_1_2271 i K d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1201 ec60404_5613_1_1216) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3100 i K d B z m (ec60404_5613_1_3061 i K d B z m)

private theorem ec60404_5613_1_3370 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1530 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1603 ec60404_5613_1_1530) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1603 ec60404_5613_1_1530 Bool.false Bool.true (ec60404_5613_1_3366 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3371 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2216 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2220 i K d B z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1267 ec60404_5613_1_1511) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2961 i K d B z m (ec60404_5613_1_3191 i K d B z m)

private theorem ec60404_5613_1_3373 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1267 ec60404_5613_1_1511) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3371 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.gapR (ec60404_5613_1_2203 i d B z m) ec60404_5613_1_171 (ec60404_5613_1_52 K) (ec60404_5613_1_2217 i d B z m) (ec60404_5613_1_2216 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2217 i d B z m)) (ec60404_5613_1_2554 i K d B z m))

private theorem ec60404_5613_1_3377 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 299)) ec60404_5613_1_1605) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1605 Bool.false (nat_lit 299) (ec60404_5613_1_3373 i K d B z m)

private theorem ec60404_5613_1_3378 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2077 z m) (ec60404_5613_1_2013 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1207 ec60404_5613_1_1203) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3094 i K d B z m (ec60404_5613_1_3097 i K d B z m)

private theorem ec60404_5613_1_3379 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1207 ec60404_5613_1_1203) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3378 i K d B z m (ec60404_5613_1_2035 z m).2

private theorem ec60404_5613_1_3383 :
    ∀ (i K d : Nat) (B : Real) (z m n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (Nat.add ec60404_5613_1_1720 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec60404_5613_1_1186) ec60404_5613_1_1213)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_1720 s → @LE.le Real Real.instLE (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3085 i K d B z m (ec60404_5613_1_3106 i K d B z m)

private theorem ec60404_5613_1_3384 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (Nat.add ec60404_5613_1_1720 (Nat.mul (Nat.succ (nat_lit 24)) (Nat.add (Nat.mul (nat_lit 4) ec60404_5613_1_1186) ec60404_5613_1_1213)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_1720 s → @LE.le Real Real.instLE (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3383 i K d B z m (nat_lit 24)

private theorem ec60404_5613_1_3385 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_1720 s → @LE.le Real Real.instLE (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3384 i K d B z m (@Eq.refl Bool Bool.true)

private theorem ec60404_5613_1_3386 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198614452666014365414300029997433841987532934065834793393200) ec60404_5613_1_991 (ec60404_5613_1_2561 i K d B z m)) ec60404_5613_1_1720 Bool.true → @LE.le Real Real.instLE (ec60404_5613_1_2015 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_5613_1_2029 z m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3385 i K d B z m Bool.true

private theorem ec60404_5613_1_3387 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1582 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1607 ec60404_5613_1_1582) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1607 ec60404_5613_1_1582 Bool.false Bool.false (ec60404_5613_1_3377 i K d B z m)

private theorem ec60404_5613_1_3388 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1462) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1462 Bool.false (nat_lit 99) (ec60404_5613_1_3379 i K d B z m)

private theorem ec60404_5613_1_3392 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1465 ec60404_5613_1_1626) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1465 ec60404_5613_1_1626 Bool.false Bool.false (ec60404_5613_1_3388 i K d B z m)

private theorem ec60404_5613_1_3404 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_486)) (Nat.add ec60404_5613_1_1153 ec60404_5613_1_1161) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3152 i K d B z m (ec60404_5613_1_3127 i K d B z m)

private theorem ec60404_5613_1_3405 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_1985 m) ec60404_5613_1_1147 → @Eq Real (ec60404_5613_1_1985 m) (ec60404_5613_1_1982 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1441 ec60404_5613_1_1147) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_1982 m) (ec60404_5613_1_1985 m) ec60404_5613_1_1441 ec60404_5613_1_1147 (ec60404_5613_1_3404 i K d B z m)

private theorem ec60404_5613_1_3406 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1983 i K d B z) (ec60404_5613_1_2017 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1127 ec60404_5613_1_1173) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3190 i K d B z m (ec60404_5613_1_3109 i K d B z m)

private theorem ec60404_5613_1_3407 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1127 ec60404_5613_1_1173) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3406 i K d B z m (ec60404_5613_1_2339 i K d B z m genericMarker)

private theorem ec60404_5613_1_3408 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 11068215329211757363199)) ec60404_5613_1_1437) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1437 Bool.true (nat_lit 11068215329211757363199) (ec60404_5613_1_3407 i K d B z m genericMarker)

private theorem ec60404_5613_1_3409 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2121 i d z m (ec60404_5613_1_2067 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1232 ec60404_5613_1_1501) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3046 i K d B z m (ec60404_5613_1_3278 i K d B z m)

private theorem ec60404_5613_1_3410 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1232 ec60404_5613_1_1501) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3409 i K d B z m ((ec60404_5613_1_2160 i d z m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_5613_1_2160 i d z m).1 (ec60404_5613_1_2169 i d z m) (ec60404_5613_1_2032 z m).1))

private theorem ec60404_5613_1_3413 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 99)) ec60404_5613_1_1598) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1598 Bool.false (nat_lit 99) (ec60404_5613_1_3410 i K d B z m)

private theorem ec60404_5613_1_3415 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1599 ec60404_5613_1_1614) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1599 ec60404_5613_1_1614 Bool.false Bool.false (ec60404_5613_1_3413 i K d B z m)

private theorem ec60404_5613_1_3417 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2018 z m) (ec60404_5613_1_2022 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1227 ec60404_5613_1_1006) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3058 i K d B z m (ec60404_5613_1_3300 i K d B z m)

private theorem ec60404_5613_1_3418 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1227 ec60404_5613_1_1006) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3417 i K d B z m (ec60404_5613_1_2405 z m)

private theorem ec60404_5613_1_3419 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 599)) ec60404_5613_1_1423) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1423 Bool.false (nat_lit 599) (ec60404_5613_1_3418 i K d B z m)

private theorem ec60404_5613_1_3420 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) (ec60404_5613_1_1940 m))) (Nat.add ec60404_5613_1_1153 ec60404_5613_1_1102) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3153 i K d B z m (ec60404_5613_1_3212 i K d B z m)

private theorem ec60404_5613_1_3421 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2022 z m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1228 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3057 i K d B z m (ec60404_5613_1_3313 i K d B z m)

private theorem ec60404_5613_1_3422 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2001 m) ec60404_5613_1_1287 → @Eq Real (ec60404_5613_1_2001 m) (ec60404_5613_1_2039 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1426 ec60404_5613_1_1287) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2039 m) (ec60404_5613_1_2001 m) ec60404_5613_1_1426 ec60404_5613_1_1287 (ec60404_5613_1_3420 i K d B z m)

private theorem ec60404_5613_1_3424 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_1794 z) (ec60404_5613_1_1983 i K d B z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1131 ec60404_5613_1_1125) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3207 i K d B z m (ec60404_5613_1_3178 i K d B z m)

private theorem ec60404_5613_1_3425 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1131 ec60404_5613_1_1125) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3424 i K d B z m (ec60404_5613_1_1976 i K d B z)

private theorem ec60404_5613_1_3426 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 11068215329211757363199)) ec60404_5613_1_1424) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1424 Bool.false (nat_lit 11068215329211757363199) (ec60404_5613_1_3425 i K d B z m)

private theorem ec60404_5613_1_3427 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2178 i d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1522 ec60404_5613_1_1057) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3132 i K d B z m (ec60404_5613_1_3268 i K d B z m)

private theorem ec60404_5613_1_3428 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1522 ec60404_5613_1_1057) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3427 i K d B z m (ec60404_5613_1_2357 i d z m)

private theorem ec60404_5613_1_3431 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1589) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1589 Bool.false (nat_lit 199) (ec60404_5613_1_3428 i K d B z m)

private theorem ec60404_5613_1_3432 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1796 z) (ec60404_5613_1_1807 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1090 ec60404_5613_1_1135) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3248 i K d B z m (ec60404_5613_1_3163 i K d B z m)

private theorem ec60404_5613_1_3433 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1090 ec60404_5613_1_1135) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3432 i K d B z m (ec60404_5613_1_1839 z)

private theorem ec60404_5613_1_3434 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1940 m) (ec60404_5613_1_1943 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1105 ec60404_5613_1_1100) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3210 i K d B z m (ec60404_5613_1_3211 i K d B z m)

private theorem ec60404_5613_1_3435 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1105 ec60404_5613_1_1100) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3434 i K d B z m (ec60404_5613_1_1929 m)

private theorem ec60404_5613_1_3436 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1568 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1590 ec60404_5613_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1590 ec60404_5613_1_1568 Bool.false Bool.false (ec60404_5613_1_3431 i K d B z m)

private theorem ec60404_5613_1_3437 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2271 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2161 i d z m) (ec60404_5613_1_2213 i K d B z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1217 ec60404_5613_1_1490) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3075 i K d B z m (ec60404_5613_1_3328 i K d B z m)

private theorem ec60404_5613_1_3438 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 760601965824805941338099063193599)) ec60404_5613_1_1415) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1415 Bool.false (nat_lit 760601965824805941338099063193599) (ec60404_5613_1_3433 i K d B z m)

private theorem ec60404_5613_1_3439 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1813 z) (ec60404_5613_1_1814 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1135 ec60404_5613_1_1074) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3186 i K d B z m (ec60404_5613_1_3235 i K d B z m)

private theorem ec60404_5613_1_3440 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1135 ec60404_5613_1_1074) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3439 i K d B z m (ec60404_5613_1_1810 z)

private theorem ec60404_5613_1_3441 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 39321599)) ec60404_5613_1_1407) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1407 Bool.false (nat_lit 39321599) (ec60404_5613_1_3435 i K d B z m)

private theorem ec60404_5613_1_3442 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_5613_1_486 ec60404_5613_1_481) (Nat.add ec60404_5613_1_1162 ec60404_5613_1_1045) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3134 i K d B z m (ec60404_5613_1_3290 i K d B z m)

private theorem ec60404_5613_1_3443 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1479 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1421 ec60404_5613_1_1479) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1421 ec60404_5613_1_1479 Bool.false Bool.false (ec60404_5613_1_3438 i K d B z m)

private theorem ec60404_5613_1_3444 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 39321599)) ec60404_5613_1_1408) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1408 Bool.false (nat_lit 39321599) (ec60404_5613_1_3440 i K d B z m)

private theorem ec60404_5613_1_3445 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1611 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1413 ec60404_5613_1_1611) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1413 ec60404_5613_1_1611 Bool.false Bool.false (ec60404_5613_1_3444 i K d B z m)

private theorem ec60404_5613_1_3446 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1975 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1166 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3125 i K d B z m (ec60404_5613_1_3313 i K d B z m)

private theorem ec60404_5613_1_3447 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1946 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1151 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3151 i K d B z m (ec60404_5613_1_3313 i K d B z m)

private theorem ec60404_5613_1_3449 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1763 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1115 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3200 i K d B z m (ec60404_5613_1_3313 i K d B z m)

private theorem ec60404_5613_1_3450 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_55 B))) (Nat.add ec60404_5613_1_1059 ec60404_5613_1_1064) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3276 i K d B z m (ec60404_5613_1_3253 i K d B z m)

private theorem ec60404_5613_1_3451 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1943 m) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1103 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3209 i K d B z m (ec60404_5613_1_3313 i K d B z m)

private theorem ec60404_5613_1_3452 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_55 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1043 ec60404_5613_1_1063) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3282 i K d B z m (ec60404_5613_1_3255 i K d B z m)

private theorem ec60404_5613_1_3453 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1043 ec60404_5613_1_1063) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3452 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2

private theorem ec60404_5613_1_3455 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (ec60404_5613_1_2181 i d B z m) ec60404_5613_1_1325 → @Eq Real (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2184 i d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1373 ec60404_5613_1_1325) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2578 i K d B z m (ec60404_5613_1_2184 i d B z m) (ec60404_5613_1_2181 i d B z m) ec60404_5613_1_1373 ec60404_5613_1_1325 (ec60404_5613_1_3450 i K d B z m)

private theorem ec60404_5613_1_3456 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1369) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1369 Bool.false (nat_lit 199) (ec60404_5613_1_3453 i K d B z m)

private theorem ec60404_5613_1_3457 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2088 z m) (ec60404_5613_1_2062 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1307 ec60404_5613_1_1422) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2757 i K d B z m (ec60404_5613_1_3421 i K d B z m)

private theorem ec60404_5613_1_3458 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1307 ec60404_5613_1_1422) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3457 i K d B z m (ec60404_5613_1_2276 z m)

private theorem ec60404_5613_1_3460 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1010 ec60404_5613_1_1092) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3321 i K d B z m (ec60404_5613_1_3216 i K d B z m)

private theorem ec60404_5613_1_3461 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1010 ec60404_5613_1_1092) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3460 i K d B z m (ec60404_5613_1_2009 i K d B z genericMarker)

private theorem ec60404_5613_1_3463 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1377 ec60404_5613_1_1414) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1377 ec60404_5613_1_1414 Bool.false Bool.false (ec60404_5613_1_3456 i K d B z m)

private theorem ec60404_5613_1_3464 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 599)) ec60404_5613_1_1584) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1584 Bool.true (nat_lit 599) (ec60404_5613_1_3458 i K d B z m)

private theorem ec60404_5613_1_3466 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 2691727763343902037262817651094611558399)) ec60404_5613_1_1368) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1368 Bool.true (nat_lit 2691727763343902037262817651094611558399) (ec60404_5613_1_3461 i K d B z genericMarker m)

private theorem ec60404_5613_1_3467 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2564 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) ec60404_5613_1_175) (Nat.add ec60404_5613_1_1082 ec60404_5613_1_1012) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3232 i K d B z m (ec60404_5613_1_3313 i K d B z m)

private theorem ec60404_5613_1_3468 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1627 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1378 ec60404_5613_1_1627) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1378 ec60404_5613_1_1627 Bool.true Bool.false (ec60404_5613_1_3466 i K d B z genericMarker m)

private theorem ec60404_5613_1_3469 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1599 ec60404_5613_1_1614) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3415 i K d B z m (ec60404_5613_1_2898 i K d hi B z m)

private theorem ec60404_5613_1_3470 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2184 i d B z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1373 ec60404_5613_1_1325) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3455 i K d B z m (ec60404_5613_1_2562 i K d B z m ec60404_5613_1_970 (ec60404_5613_1_2181 i d B z m) (ec60404_5613_1_2558 i K d B z m) (ec60404_5613_1_2597 i K d B z m))

private theorem ec60404_5613_1_3471 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1373 ec60404_5613_1_1325) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3470 i K d B z m (ec60404_5613_1_2388 i d B z m)

private theorem ec60404_5613_1_3472 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LE.le Real Real.instLE ec60404_5613_1_127 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1001 ec60404_5613_1_1044) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3315 i K d B z m (ec60404_5613_1_3275 i K d B z m)

private theorem ec60404_5613_1_3473 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1001 ec60404_5613_1_1044) Bool.false :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) ↦ ec60404_5613_1_3472 i K d B z m hb

private theorem ec60404_5613_1_3474 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1575) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1575 Bool.false (nat_lit 199) (ec60404_5613_1_3471 i K d B z m)

private theorem ec60404_5613_1_3475 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_2001 m) (ec60404_5613_1_2039 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1426 ec60404_5613_1_1287) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3422 i K d B z m (ec60404_5613_1_2858 i K d B z m)

private theorem ec60404_5613_1_3476 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1426 ec60404_5613_1_1287) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3475 i K d B z m (ec60404_5613_1_2334 i K d B z m genericMarker)

private theorem ec60404_5613_1_3477 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 199)) ec60404_5613_1_1353) Bool.false :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1353 Bool.false (nat_lit 199) (ec60404_5613_1_3473 i K d B hb z m)

private theorem ec60404_5613_1_3478 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1649 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1577 ec60404_5613_1_1649) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1577 ec60404_5613_1_1649 Bool.false Bool.true (ec60404_5613_1_3474 i K d B z m)

private theorem ec60404_5613_1_3479 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 39321599)) ec60404_5613_1_1580) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1580 Bool.false (nat_lit 39321599) (ec60404_5613_1_3476 i K d B z m genericMarker)

private theorem ec60404_5613_1_3481 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1029 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1356 ec60404_5613_1_1029) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1356 ec60404_5613_1_1029 Bool.false Bool.true (ec60404_5613_1_3477 i K d B hb z m)

private theorem ec60404_5613_1_3482 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1585 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1581 ec60404_5613_1_1585) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1581 ec60404_5613_1_1585 Bool.false Bool.true (ec60404_5613_1_3479 i K d B z m genericMarker)

private theorem ec60404_5613_1_3483 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_5613_1_482 ec60404_5613_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1046 ec60404_5613_1_1008) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3296 i K d B z m (ec60404_5613_1_3312 i K d B z m)

private theorem ec60404_5613_1_3484 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1046 ec60404_5613_1_1008) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3483 i K d B z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_5613_1_3485 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 25769803775)) ec60404_5613_1_1354) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1354 Bool.true (nat_lit 25769803775) (ec60404_5613_1_3484 i K d B z m)

private theorem ec60404_5613_1_3486 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1442 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1358 ec60404_5613_1_1442) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1358 ec60404_5613_1_1442 Bool.true Bool.true (ec60404_5613_1_3485 i K d B z m)

private theorem ec60404_5613_1_3489 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1525 ec60404_5613_1_1464) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3206 i K d hi hk B z m (ec60404_5613_1_3367 i K d hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3491 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1514 ec60404_5613_1_1636) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3214 i K d B z m (ec60404_5613_1_3368 i K d B z m)

private theorem ec60404_5613_1_3492 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1290 ec60404_5613_1_1427) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2993 i K d B z m (ec60404_5613_1_3426 i K d B z m)

private theorem ec60404_5613_1_3493 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1486 ec60404_5613_1_1503) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3351 i K d B z m (ec60404_5613_1_3297 i K d B z m)

private theorem ec60404_5613_1_3494 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @Eq Real (ec60404_5613_1_1985 m) (ec60404_5613_1_1982 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1441 ec60404_5613_1_1147) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3405 i K d B z m (ec60404_5613_1_3155 i K d B z m)

private theorem ec60404_5613_1_3495 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1441 ec60404_5613_1_1147) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3494 i K d B z m (ec60404_5613_1_2322 i K d B z m genericMarker)

private theorem ec60404_5613_1_3496 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 2576980377599)) ec60404_5613_1_1566) Bool.false :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1566 Bool.false (nat_lit 2576980377599) (ec60404_5613_1_3495 i K d B z m genericMarker)

private theorem ec60404_5613_1_3499 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1517 ec60404_5613_1_1428) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3175 i K d B z m (ec60404_5613_1_3419 i K d B z m)

private theorem ec60404_5613_1_3501 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2063 m) (ec60404_5613_1_2021 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1187 ec60404_5613_1_1397) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3122 i K d B z m (ec60404_5613_1_3446 i K d B z m)

private theorem ec60404_5613_1_3502 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1187 ec60404_5613_1_1397) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3501 i K d B z m (ec60404_5613_1_2358 i K d B z m genericMarker)

private theorem ec60404_5613_1_3503 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 168887563006771199)) ec60404_5613_1_1558) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1558 Bool.true (nat_lit 168887563006771199) (ec60404_5613_1_3502 i K d B z m genericMarker)

private theorem ec60404_5613_1_3504 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1651 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1559 ec60404_5613_1_1651) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1559 ec60404_5613_1_1651 Bool.true Bool.false (ec60404_5613_1_3503 i K d B z m genericMarker)

private theorem ec60404_5613_1_3505 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2020 m) (ec60404_5613_1_1981 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1175 ec60404_5613_1_1394) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3133 i K d B z m (ec60404_5613_1_3447 i K d B z m)

private theorem ec60404_5613_1_3506 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1175 ec60404_5613_1_1394) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3505 i K d B z m (ec60404_5613_1_2340 i K d B z m genericMarker)

private theorem ec60404_5613_1_3507 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 2577019699199)) ec60404_5613_1_1553) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1553 Bool.true (nat_lit 2577019699199) (ec60404_5613_1_3506 i K d B z m genericMarker)

private theorem ec60404_5613_1_3510 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_2027 m) (ec60404_5613_1_1990 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1158 ec60404_5613_1_1380) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3170 i K d B z m (ec60404_5613_1_3451 i K d B z m)

private theorem ec60404_5613_1_3511 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1829 z) (ec60404_5613_1_1800 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1143 ec60404_5613_1_1382) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3187 i K d B z m (ec60404_5613_1_3449 i K d B z m)

private theorem ec60404_5613_1_3512 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1143 ec60404_5613_1_1382) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3511 i K d B z m (ec60404_5613_1_1862 z)

private theorem ec60404_5613_1_3513 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1158 ec60404_5613_1_1380) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3510 i K d B z m (ec60404_5613_1_2151 m)

private theorem ec60404_5613_1_3514 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 11605864957043547688874803199)) ec60404_5613_1_1535) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1535 Bool.true (nat_lit 11605864957043547688874803199) (ec60404_5613_1_3512 i K d B z m)

private theorem ec60404_5613_1_3515 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 39321599)) ec60404_5613_1_1536) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1536 Bool.true (nat_lit 39321599) (ec60404_5613_1_3513 i K d B z m)

private theorem ec60404_5613_1_3516 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1653 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1537 ec60404_5613_1_1653) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1537 ec60404_5613_1_1653 Bool.true Bool.true (ec60404_5613_1_3515 i K d B z m)

private theorem ec60404_5613_1_3517 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_5613_1_170 ec60404_5613_1_684 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1021 ec60404_5613_1_1406) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3298 i K d B z m (ec60404_5613_1_3442 i K d B z m)

private theorem ec60404_5613_1_3518 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1021 ec60404_5613_1_1406) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3517 i K d B z m ec60404_5613_1_1683

private theorem ec60404_5613_1_3519 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 2576980377599)) ec60404_5613_1_1527) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1527 Bool.true (nat_lit 2576980377599) (ec60404_5613_1_3518 i K d B z m)

private theorem ec60404_5613_1_3520 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1095 ec60404_5613_1_1367) Bool.true :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3230 i K d B z m (ec60404_5613_1_3467 i K d B z m)

private theorem ec60404_5613_1_3521 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1095 ec60404_5613_1_1367) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3520 i K d B z m (ec60404_5613_1_2010 i K d B z genericMarker)

private theorem ec60404_5613_1_3522 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ (nat_lit 41072506154539520832257349412454399)) ec60404_5613_1_1518) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2577 i K d B z m ec60404_5613_1_1518 Bool.true (nat_lit 41072506154539520832257349412454399) (ec60404_5613_1_3521 i K d B z genericMarker m)

private theorem ec60404_5613_1_3523 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1545 ec60404_5613_1_1624) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2962 i K d B z m (ec60404_5613_1_3499 i K d B z m)

private theorem ec60404_5613_1_3524 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1556 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1523 ec60404_5613_1_1556) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1523 ec60404_5613_1_1556 Bool.true Bool.true (ec60404_5613_1_3522 i K d B z genericMarker m)

private theorem ec60404_5613_1_3525 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1656 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1658 ec60404_5613_1_1656) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1658 ec60404_5613_1_1656 Bool.false Bool.false (ec60404_5613_1_3523 i K d B z m)

private theorem ec60404_5613_1_3527 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1421 ec60404_5613_1_1479) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3443 i K d B z m (ec60404_5613_1_3352 i K d B z m)

private theorem ec60404_5613_1_3535 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1356 ec60404_5613_1_1029) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) ↦ ec60404_5613_1_3481 i K d B hb z m (ec60404_5613_1_3322 i K d B z m)

private theorem ec60404_5613_1_3536 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1623 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1494 ec60404_5613_1_1623) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1494 ec60404_5613_1_1623 Bool.true Bool.true (ec60404_5613_1_3535 i K d B hb z m)

private theorem ec60404_5613_1_3537 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1466 ec60404_5613_1_1663) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3349 i K d hi B z m (ec60404_5613_1_3469 i K d hi B z m)

private theorem ec60404_5613_1_3538 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1675 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1679 ec60404_5613_1_1675) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1679 ec60404_5613_1_1675 Bool.false Bool.true (ec60404_5613_1_3537 i K d hi B z m)

private theorem ec60404_5613_1_3546 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1607 ec60404_5613_1_1582) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3387 i K d B z m (ec60404_5613_1_3492 i K d B z m)

private theorem ec60404_5613_1_3547 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1465 ec60404_5613_1_1626) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3392 i K d B z m (ec60404_5613_1_3493 i K d B z m)

private theorem ec60404_5613_1_3549 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1661 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1655 ec60404_5613_1_1661) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1655 ec60404_5613_1_1661 Bool.false Bool.false (ec60404_5613_1_3547 i K d B z m)

private theorem ec60404_5613_1_3550 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1358 ec60404_5613_1_1442) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3486 i K d B z m (ec60404_5613_1_3408 i K d B z m genericMarker)

private theorem ec60404_5613_1_3551 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1377 ec60404_5613_1_1414) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3463 i K d B z m (ec60404_5613_1_3441 i K d B z m)

private theorem ec60404_5613_1_3556 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1581 ec60404_5613_1_1585) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3482 i K d B z m genericMarker (ec60404_5613_1_3464 i K d B z m)

private theorem ec60404_5613_1_3557 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1590 ec60404_5613_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3436 i K d B z m (ec60404_5613_1_3496 i K d B z m genericMarker)

private theorem ec60404_5613_1_3558 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1603 ec60404_5613_1_1530) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3370 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3519 i K d B z m)

private theorem ec60404_5613_1_3559 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1378 ec60404_5613_1_1627) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3468 i K d B z genericMarker m (ec60404_5613_1_3489 i K d hi hk hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3561 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1662 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1652 ec60404_5613_1_1662) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1652 ec60404_5613_1_1662 Bool.true Bool.true (ec60404_5613_1_3559 i K d hi hk hd B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3563 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1543 ec60404_5613_1_1596) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3006 i K d B z m (ec60404_5613_1_3551 i K d B z m)

private theorem ec60404_5613_1_3564 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1643 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1648 ec60404_5613_1_1643) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1648 ec60404_5613_1_1643 Bool.false Bool.false (ec60404_5613_1_3563 i K d B z m)

private theorem ec60404_5613_1_3600 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1052 ec60404_5613_1_1601) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3318 i K d B z m (ec60404_5613_1_3550 i K d B z m genericMarker)

private theorem ec60404_5613_1_3601 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1413 ec60404_5613_1_1611) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3445 i K d B z m (ec60404_5613_1_3527 i K d B z m)

private theorem ec60404_5613_1_3603 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1523 ec60404_5613_1_1556) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3524 i K d B z genericMarker m (ec60404_5613_1_3507 i K d B z m genericMarker_1)

private theorem ec60404_5613_1_3604 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1655 ec60404_5613_1_1661) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3549 i K d B z m (ec60404_5613_1_3491 i K d B z m)

private theorem ec60404_5613_1_3605 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1577 ec60404_5613_1_1649) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3478 i K d B z m (ec60404_5613_1_3558 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3611 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1658 ec60404_5613_1_1656) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3525 i K d B z m (ec60404_5613_1_3546 i K d B z m)

private theorem ec60404_5613_1_3612 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1559 ec60404_5613_1_1651) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3504 i K d B z m genericMarker (ec60404_5613_1_3557 i K d B z m genericMarker)

private theorem ec60404_5613_1_3613 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1672 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1673 ec60404_5613_1_1672) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1673 ec60404_5613_1_1672 Bool.true Bool.true (ec60404_5613_1_3612 i K d B z m genericMarker)

private theorem ec60404_5613_1_3614 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1537 ec60404_5613_1_1653) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3516 i K d B z m (ec60404_5613_1_3556 i K d B z m genericMarker)

private theorem ec60404_5613_1_3615 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1494 ec60404_5613_1_1623) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3536 i K d B hb z m (ec60404_5613_1_3600 i K d B z m genericMarker)

private theorem ec60404_5613_1_3616 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1654 ec60404_5613_1_1693) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1654 ec60404_5613_1_1693 Bool.true Bool.false (ec60404_5613_1_3615 i K d B hb z m genericMarker)

private theorem ec60404_5613_1_3617 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1648 ec60404_5613_1_1643) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3564 i K d B z m (ec60404_5613_1_3601 i K d B z m)

private theorem ec60404_5613_1_3618 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1690 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1684 ec60404_5613_1_1690) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1684 ec60404_5613_1_1690 Bool.false Bool.false (ec60404_5613_1_3617 i K d B z m)

private theorem ec60404_5613_1_3619 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1679 ec60404_5613_1_1675) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3538 i K d hi B z m (ec60404_5613_1_3605 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3620 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1691 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1703 ec60404_5613_1_1691) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1703 ec60404_5613_1_1691 Bool.true Bool.true (ec60404_5613_1_3619 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3625 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1673 ec60404_5613_1_1672) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3613 i K d B z m genericMarker (ec60404_5613_1_3614 i K d B z m genericMarker)

private theorem ec60404_5613_1_3626 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1654 ec60404_5613_1_1693) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3616 i K d B hb z m genericMarker (ec60404_5613_1_3604 i K d B z m)

private theorem ec60404_5613_1_3627 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1712 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1706 ec60404_5613_1_1712) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1706 ec60404_5613_1_1712 Bool.true Bool.false (ec60404_5613_1_3626 i K d B hb z m genericMarker)

private theorem ec60404_5613_1_3628 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1684 ec60404_5613_1_1690) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3618 i K d B z m (ec60404_5613_1_3611 i K d B z m)

private theorem ec60404_5613_1_3629 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1706 ec60404_5613_1_1712) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3627 i K d B hb z m genericMarker (ec60404_5613_1_3628 i K d B z m)

private theorem ec60404_5613_1_3630 :
    ∀ (i K d : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) ec60404_5613_1_1718 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add ec60404_5613_1_1716 ec60404_5613_1_1718) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2573 i K d B z m ec60404_5613_1_1716 ec60404_5613_1_1718 Bool.true Bool.true (ec60404_5613_1_3629 i K d B hb z m genericMarker)

private theorem ec60404_5613_1_3641 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_5613_1_2261 z m

private theorem ec60404_5613_1_3642 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1762 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1762 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2051 z m

private theorem ec60404_5613_1_3643 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2013 z m)) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2046 z m

private theorem ec60404_5613_1_3645 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_424 d) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2252 z m

private theorem ec60404_5613_1_3647 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_373 (ec60404_5613_1_2197 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2480 z m

private theorem ec60404_5613_1_3650 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_70 ec60404_5613_1_611 :=
  fun (z m : Nat) ↦ ec60404_5613_1_2548 z m

private theorem ec60404_5613_1_3651 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2260 z m

private theorem ec60404_5613_1_3653 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_406 (ec60404_5613_1_2241 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2399 z m

private theorem ec60404_5613_1_3654 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) ec60404_5613_1_127 ec60404_5613_1_435 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_127) (Nat.mul n ec60404_5613_1_435) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2267 z m

private theorem ec60404_5613_1_3655 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 d) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2255 z m

private theorem ec60404_5613_1_3656 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2262 z m

private theorem ec60404_5613_1_3657 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ ec60404_5613_1_2256 z m

private theorem ec60404_5613_1_3658 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2559 z m

private theorem ec60404_5613_1_3659 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 ec60404_5613_1_261) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2514 z m

private theorem ec60404_5613_1_3660 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2259 z m

private theorem ec60404_5613_1_3662 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_163 (ec60404_5613_1_1843 z) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2544 z m

private theorem ec60404_5613_1_3664 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ ec60404_5613_1_2264 z m

private theorem ec60404_5613_1_3665 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_261 (ec60404_5613_1_2109 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2515 z m

private theorem ec60404_5613_1_3666 :
    ∀ (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.mul (Nat.succ n) k) s :=
  fun (z m : Nat) ↦ ec60404_5613_1_2258 z m

private theorem ec60404_5613_1_3667 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2251 z m

private theorem ec60404_5613_1_3668 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2263 z m

private theorem ec60404_5613_1_3669 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_234 (ec60404_5613_1_1871 z) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2538 z m

private theorem ec60404_5613_1_3670 :
    ∀ (i K d : Nat) (B : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2573 i K d B z m

private theorem ec60404_5613_1_3671 :
    ∀ (i K d : Nat) (B : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_2577 i K d B z m

private theorem ec60404_5613_1_3673 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), Not (ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m)) → @LT.lt Real Real.instLT (ec60404_5613_1_3649 z m) (ec60404_5613_1_3672 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (h : Not (ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec60404_5613_1_3672 i K d B z m) (ec60404_5613_1_3649 z m) h

private theorem ec60404_5613_1_3675 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) ec60404_5613_1_127 ec60404_5613_1_435 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_127) (Nat.mul n ec60404_5613_1_435) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3654 z m

private theorem ec60404_5613_1_3676 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_234 (ec60404_5613_1_1871 z) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3669 z m

private theorem ec60404_5613_1_3677 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3660 z m

private theorem ec60404_5613_1_3678 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_5613_1_3641 z m

private theorem ec60404_5613_1_3679 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_424 d) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3645 z m

private theorem ec60404_5613_1_3680 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ ec60404_5613_1_3657 z m

private theorem ec60404_5613_1_3681 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3651 z m

private theorem ec60404_5613_1_3682 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3668 z m

private theorem ec60404_5613_1_3683 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 ec60404_5613_1_261) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3659 z m

private theorem ec60404_5613_1_3684 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3658 z m

private theorem ec60404_5613_1_3685 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_373 (ec60404_5613_1_2197 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3647 z m

private theorem ec60404_5613_1_3687 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3667 z m

private theorem ec60404_5613_1_3689 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_70 ec60404_5613_1_611 :=
  fun (z m : Nat) ↦ ec60404_5613_1_3650 z m

private theorem ec60404_5613_1_3693 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2013 z m)) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3643 z m

private theorem ec60404_5613_1_3694 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_163 (ec60404_5613_1_1843 z) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3662 z m

private theorem ec60404_5613_1_3695 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954352600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954352600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954352600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_424 d) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3655 z m

private theorem ec60404_5613_1_3697 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ ec60404_5613_1_3664 z m

private theorem ec60404_5613_1_3698 :
    ∀ (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2253 z m) (Nat.mul (Nat.succ n) k) s :=
  fun (z m : Nat) ↦ ec60404_5613_1_3666 z m

private theorem ec60404_5613_1_3699 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_406 (ec60404_5613_1_2241 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3653 z m

private theorem ec60404_5613_1_3700 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) ec60404_5613_1_261 (ec60404_5613_1_2109 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3665 z m

private theorem ec60404_5613_1_3701 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1762 z) → @LE.le Real Real.instLE (ec60404_5613_1_1762 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1762 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1762 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1762 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3642 z m

private theorem ec60404_5613_1_3702 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2253 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (z m : Nat) ↦ ec60404_5613_1_3656 z m

private theorem ec60404_5613_1_3703 :
    ∀ (i K d : Nat) (B : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3670 i K d B z m

private theorem ec60404_5613_1_3704 :
    ∀ (i K d : Nat) (B : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2564 i K d B z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d : Nat) (B : Real) (z m : Nat) ↦ ec60404_5613_1_3671 i K d B z m

private theorem ec60404_5613_1_3706 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), Not (ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m)) → @LT.lt Real Real.instLT (ec60404_5613_1_3649 z m) (ec60404_5613_1_3672 i K d B z m) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (h : Not (ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m))) ↦ ec60404_5613_1_3673 i K d B z m h

private theorem ec60404_5613_1_3707 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → Not (ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m)) → False :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) (h : Not (ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m))) ↦ ec60404_5613_1_3640_q847 i K d hi hk hd B hb z genericMarker m genericMarker_1 fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec60404_5613_1_2229 i K d B z m) (ec60404_5613_1_2015 z m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 241785163922925834954352600) ec60404_5613_1_424 (ec60404_5613_1_2248 z m) (Nat.add ec60404_5613_1_1410 ec60404_5613_1_1586) (ec60404_5613_1_3682 z m ec60404_5613_1_1410 ec60404_5613_1_1586 Bool.true Bool.true (ec60404_5613_1_3682 z m ec60404_5613_1_1114 ec60404_5613_1_1093 Bool.true Bool.true (ec60404_5613_1_3682 z m ec60404_5613_1_986 ec60404_5613_1_514 Bool.false Bool.true (ec60404_5613_1_3698 z m ec60404_5613_1_968 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_3690 z m) (ec60404_5613_1_3686 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_3692 z m) ec60404_5613_1_467) ec60404_5613_1_568 ec60404_5613_1_757 (ec60404_5613_1_3679 z m ec60404_5613_1_344 (ec60404_5613_1_3686 z m) (ec60404_5613_1_3696 z m) (ec60404_5613_1_3685 z m)) (ec60404_5613_1_3702 z m (ec60404_5613_1_3692 z m) ec60404_5613_1_467 ec60404_5613_1_539 ec60404_5613_1_499 (ec60404_5613_1_3695 z m ec60404_5613_1_234 (ec60404_5613_1_3692 z m) (ec60404_5613_1_1871 z) (ec60404_5613_1_3700 z m)) (ec60404_5613_1_3681 z m ec60404_5613_1_445 ec60404_5613_1_471 (nat_lit 2) (ec60404_5613_1_3695 z m ec60404_5613_1_26 ec60404_5613_1_445 ec60404_5613_1_290 (ec60404_5613_1_3689 z m)))) (ec60404_5613_1_2053 z m (ec60404_5613_1_2029 z m) (ec60404_5613_1_2360 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_3386 i K d B z m (ec60404_5613_1_3630 i K d B hb z m genericMarker_1 (ec60404_5613_1_3703 i K d B z m ec60404_5613_1_1714 ec60404_5613_1_1715 Bool.true Bool.true (ec60404_5613_1_3703 i K d B z m ec60404_5613_1_1687 ec60404_5613_1_1698 Bool.true Bool.true (ec60404_5613_1_3703 i K d B z m ec60404_5613_1_1631 ec60404_5613_1_1670 Bool.true Bool.true (ec60404_5613_1_3703 i K d B z m ec60404_5613_1_1470 ec60404_5613_1_1539 Bool.true Bool.true (ec60404_5613_1_3704 i K d B z m ec60404_5613_1_1468 Bool.true (nat_lit 99) (ec60404_5613_1_3369 i K d B z m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec60404_5613_1_3691 z m) (ec60404_5613_1_3705 i K d B z m) (ec60404_5613_1_3706 i K d B z m h) (ec60404_5613_1_3693 z m)))) (ec60404_5613_1_3514 i K d B z m)) (ec60404_5613_1_3703 i K d B z m ec60404_5613_1_1593 ec60404_5613_1_1638 Bool.false Bool.true (ec60404_5613_1_3704 i K d B z m ec60404_5613_1_1591 Bool.false (nat_lit 99) (ec60404_5613_1_3437 i K d B z m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_2158 i d z m) (ec60404_5613_1_2198 i K d B z m)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_3691 z m) (ec60404_5613_1_3705 i K d B z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_3691 z m) (ec60404_5613_1_3693 z m)) (ec60404_5613_1_3706 i K d B z m h))))) (ec60404_5613_1_3603 i K d B z genericMarker m genericMarker_1))) (ec60404_5613_1_3625 i K d B z m genericMarker_1)) (ec60404_5613_1_3620 i K d hi B z genericMarker m genericMarker_1 (ec60404_5613_1_3561 i K d hi hk hd B z genericMarker m genericMarker_1 (ec60404_5613_1_3082 i K d hi B z genericMarker m genericMarker_1 (ec60404_5613_1_3005 i K d hi B z m (ec60404_5613_1_3704 i K d B z m ec60404_5613_1_1496 Bool.true (nat_lit 74) (ec60404_5613_1_3317 i K d B z m h_1)))))))))))) (ec60404_5613_1_3698 z m ec60404_5613_1_488 Bool.true (nat_lit 60446290980731458682879929) (ec60404_5613_1_3678 z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_3690 z m)) (ec60404_5613_1_3684 z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec60404_5613_1_3682 z m ec60404_5613_1_701 ec60404_5613_1_842 Bool.true Bool.false (ec60404_5613_1_3678 z m ec60404_5613_1_482 ec60404_5613_1_173 ec60404_5613_1_506 ec60404_5613_1_463 (ec60404_5613_1_3677 z m ec60404_5613_1_445 ec60404_5613_1_476 (nat_lit 100) (ec60404_5613_1_3679 z m ec60404_5613_1_26 ec60404_5613_1_445 ec60404_5613_1_290 (ec60404_5613_1_3689 z m))) (ec60404_5613_1_3675 z m (nat_lit 70) (ec60404_5613_1_3684 z m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec60404_5613_1_3698 z m ec60404_5613_1_823 Bool.false (nat_lit 49) (ec60404_5613_1_3697 z m (ec60404_5613_1_1799 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 43) (ec60404_5613_1_1752 z)) ec60404_5613_1_516 ec60404_5613_1_569 (ec60404_5613_1_3679 z m ec60404_5613_1_163 (ec60404_5613_1_1799 z) (ec60404_5613_1_1843 z) (ec60404_5613_1_3676 z m)) (ec60404_5613_1_3681 z m (ec60404_5613_1_1752 z) ec60404_5613_1_553 (nat_lit 43) (ec60404_5613_1_3683 z m)) (ec60404_5613_1_1830 z).2.1)))) (ec60404_5613_1_3682 z m ec60404_5613_1_1279 ec60404_5613_1_1445 Bool.true Bool.true (ec60404_5613_1_3682 z m ec60404_5613_1_829 ec60404_5613_1_1017 Bool.false Bool.true (ec60404_5613_1_3698 z m ec60404_5613_1_808 Bool.false (nat_lit 49) (ec60404_5613_1_3680 z m (ec60404_5613_1_1805 z) (ec60404_5613_1_1797 z) ec60404_5613_1_571 ec60404_5613_1_501 (ec60404_5613_1_3677 z m (ec60404_5613_1_1752 z) ec60404_5613_1_545 (nat_lit 44) (ec60404_5613_1_3679 z m ec60404_5613_1_261 (ec60404_5613_1_1752 z) (ec60404_5613_1_2109 z m) (ec60404_5613_1_2501 z m))) (ec60404_5613_1_3695 z m ec60404_5613_1_70 (ec60404_5613_1_1797 z) ec60404_5613_1_611 (ec60404_5613_1_3694 z m)) (ec60404_5613_1_1838 z))) (ec60404_5613_1_3698 z m ec60404_5613_1_998 Bool.true (nat_lit 49) (ec60404_5613_1_3678 z m (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) ec60404_5613_1_617 ec60404_5613_1_758 (ec60404_5613_1_3677 z m (ec60404_5613_1_1802 z) ec60404_5613_1_601 (nat_lit 65536) (ec60404_5613_1_3679 z m ec60404_5613_1_406 (ec60404_5613_1_1802 z) (ec60404_5613_1_3674 z m) (ec60404_5613_1_3687 z m))) (ec60404_5613_1_3702 z m (ec60404_5613_1_1752 z) ec60404_5613_1_175 ec60404_5613_1_553 ec60404_5613_1_466 (ec60404_5613_1_3683 z m) (ec60404_5613_1_3675 z m (nat_lit 1048576) (ec60404_5613_1_3684 z m))) (ec60404_5613_1_2010 i K d B z genericMarker)))) (ec60404_5613_1_3682 z m ec60404_5613_1_1005 ec60404_5613_1_1285 Bool.false Bool.true (ec60404_5613_1_3698 z m ec60404_5613_1_990 Bool.false (nat_lit 49) (ec60404_5613_1_3697 z m (ec60404_5613_1_3692 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1799 z) (ec60404_5613_1_2028 m)) ec60404_5613_1_531 ec60404_5613_1_840 (ec60404_5613_1_3679 z m ec60404_5613_1_234 (ec60404_5613_1_3692 z m) (ec60404_5613_1_1871 z) (ec60404_5613_1_3700 z m)) (ec60404_5613_1_3702 z m (ec60404_5613_1_1799 z) (ec60404_5613_1_2028 m) ec60404_5613_1_517 ec60404_5613_1_586 (ec60404_5613_1_3695 z m ec60404_5613_1_163 (ec60404_5613_1_1799 z) (ec60404_5613_1_1843 z) (ec60404_5613_1_3676 z m)) (ec60404_5613_1_3695 z m ec60404_5613_1_373 (ec60404_5613_1_2028 m) (ec60404_5613_1_3688 z m) (ec60404_5613_1_3699 z m))) ((ec60404_5613_1_3701 z m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_5613_1_3701 z m).1 ((ec60404_5613_1_1830 z).1 (ec60404_5613_1_2006 i K d B z genericMarker)) (ec60404_5613_1_2341 i K d B z m genericMarker_1))))) (ec60404_5613_1_3682 z m ec60404_5613_1_1016 ec60404_5613_1_843 Bool.false Bool.true (ec60404_5613_1_3698 z m ec60404_5613_1_1004 Bool.false (nat_lit 49) (ec60404_5613_1_3680 z m (ec60404_5613_1_2070 z m) (ec60404_5613_1_3686 z m) ec60404_5613_1_822 ec60404_5613_1_565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_3690 z m) (ec60404_5613_1_1797 z) (ec60404_5613_1_2028 m) ec60404_5613_1_512 ec60404_5613_1_591 (ec60404_5613_1_3679 z m ec60404_5613_1_70 (ec60404_5613_1_1797 z) ec60404_5613_1_611 (ec60404_5613_1_3694 z m)) (ec60404_5613_1_3679 z m ec60404_5613_1_373 (ec60404_5613_1_2028 m) (ec60404_5613_1_3688 z m) (ec60404_5613_1_3699 z m))) (ec60404_5613_1_3695 z m ec60404_5613_1_344 (ec60404_5613_1_3686 z m) (ec60404_5613_1_3696 z m) (ec60404_5613_1_3685 z m)) (ec60404_5613_1_2373 i K d B z genericMarker m genericMarker_1))) (ec60404_5613_1_3698 z m ec60404_5613_1_821 Bool.true (nat_lit 3276799) (ec60404_5613_1_3678 z m ec60404_5613_1_180 (ec60404_5613_1_1802 z) ec60404_5613_1_464 ec60404_5613_1_603 (ec60404_5613_1_3677 z m ec60404_5613_1_127 ec60404_5613_1_444 (nat_lit 18446744073709551616) (ec60404_5613_1_3679 z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954352600)) (ec60404_5613_1_2556 z m))) (ec60404_5613_1_3695 z m ec60404_5613_1_406 (ec60404_5613_1_1802 z) (ec60404_5613_1_3674 z m) (ec60404_5613_1_3687 z m)) (ec60404_5613_1_2009 i K d B z genericMarker))))))) (@Eq.refl Bool Bool.true)

private theorem ec60404_5613_1_3708 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ @Classical.byContradiction (ec60404_5613_1_16 (ec60404_5613_1_2269 i K d B z m) (ec60404_5613_1_2031 z m)) (ec60404_5613_1_3707 i K d hi hk hd B hb z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3709_q847_oai :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → ec60404_5613_1_16 (ec60404_5613_1_2227 i K d B z m) (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_1915 z m)) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ @id (ec60404_5613_1_16 (ec60404_5613_1_2227 i K d B z m) (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_1915 z m))) (ec60404_5613_1_3708 i K d hi hk hd B hb z genericMarker m genericMarker_1)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3709_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_5613_1_3709_q847_oai
