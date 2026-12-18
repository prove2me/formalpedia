-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9610_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:28:20.407482+00:00
-- url     : https://prove2.me/submissions/0d05d453-3ed6-4d97-8df0-74e3b7bcfab8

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
import Theorems.hex_92.hex_cd.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9302_q847
import Theorems.hex_8e.hex_85.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9308_q847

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

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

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

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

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

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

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

end OAI.NumberTheory.Transcendence.Arith.Scl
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

private theorem ec60404_4710_1_83 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)

private theorem ec60404_4710_1_132 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_136 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_158 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_132 (nat_lit 0)

private theorem ec60404_4710_1_176 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_136 (nat_lit 0)

private theorem ec60404_4710_1_178 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_4710_1_51 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_4710_1_51

private theorem ec60404_4710_1_222 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_176 (nat_lit 1)

private theorem ec60404_4710_1_227 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec60404_4710_1_158 (nat_lit 64)

private theorem ec60404_4710_1_238 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec60404_4710_1_143 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec60404_4710_1_143) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec60404_4710_1_143

private theorem ec60404_4710_1_239 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec60404_4710_1_220 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec60404_4710_1_220

private theorem ec60404_4710_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec60404_4710_1_220 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_220

private theorem ec60404_4710_1_261 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_276 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s ec60404_4710_1_148 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_299 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1352) ec60404_4710_1_172 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_315 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_148 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_317 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_322 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_323 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s ec60404_4710_1_175 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_328 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec60404_4710_1_175 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_348 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s ec60404_4710_1_172 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec60404_4710_1_172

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

private theorem ec60404_4710_1_408 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s ec60404_4710_1_259 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_421 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_422 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_431 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec60404_4710_1_273 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_432 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_433 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_492 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_494 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec60404_4710_1_393

private theorem ec60404_4710_1_504 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_510 :
    ∀ (y : Real), @LT.lt Real Real.instLT ec60404_4710_1_365 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) y ec60404_4710_1_365) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew ec60404_4710_1_365

private theorem ec60404_4710_1_520 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s ec60404_4710_1_273 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_532 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE ec60404_4710_1_373 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_4710_1_373

private theorem ec60404_4710_1_547 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_593 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s ec60404_4710_1_449 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_643 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_654 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec60404_4710_1_449 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_659 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_700 :
    @LE.le Real Real.instLE ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_709 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_222 ec60404_4710_1_232

private theorem ec60404_4710_1_773 :
    ∀ (j : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_133 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_365)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_133 j) ec60404_4710_1_365

private theorem ec60404_4710_1_804 :
    ∀ (j n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec60404_4710_1_730 j)

private theorem ec60404_4710_1_936 :
    ∀ (j : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_880 j)

private theorem ec60404_4710_1_1040 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_510 (ec60404_4710_1_133 j) (ec60404_4710_1_397 j hj).1

private theorem ec60404_4710_1_1105 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_382) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_382 ec60404_4710_1_232 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_197)

private theorem ec60404_4710_1_1139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv Real Real.instInv ec60404_4710_1_961) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 4) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec60404_4710_1_961 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

private theorem ec60404_4710_1_1216 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_4710_1_1160 D R)

private theorem ec60404_4710_1_1276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_980) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_980 ec60404_4710_1_232 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1329 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_365 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_4710_1_365 ec60404_4710_1_232 Bool.false (nat_lit 1) ec60404_4710_1_252)

private theorem ec60404_4710_1_1480 :
    @LE.le Real Real.instLE ec60404_4710_1_232 ec60404_4710_1_382 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_1105

private theorem ec60404_4710_1_1487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv Real Real.instInv ec60404_4710_1_1325) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 2) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec60404_4710_1_1325 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_148 ec60404_4710_1_1402 :=
  ec60404_4710_1_276 ec60404_4710_1_1402

private theorem ec60404_4710_1_1555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  ec60404_4710_1_352 ec60404_4710_1_1402

private theorem ec60404_4710_1_1557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  ec60404_4710_1_349 ec60404_4710_1_1402

private theorem ec60404_4710_1_1598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_214 ec60404_4710_1_1464 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1611 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1615 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 d) :=
  ec60404_4710_1_317 ec60404_4710_1_1429

private theorem ec60404_4710_1_1617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_168 ec60404_4710_1_1421 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1618 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 ec60404_4710_1_172 ec60404_4710_1_1429 :=
  ec60404_4710_1_348 ec60404_4710_1_1429

private theorem ec60404_4710_1_1619 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172 d) :=
  ec60404_4710_1_261 ec60404_4710_1_1429

private theorem ec60404_4710_1_1621 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1603

private theorem ec60404_4710_1_1635 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1614

private theorem ec60404_4710_1_1636 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1603

private theorem ec60404_4710_1_1645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1603

private theorem ec60404_4710_1_1672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1614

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

private theorem ec60404_4710_1_1966 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1968 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1972 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1988 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_259 (ec60404_4710_1_1735 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_2013 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2015 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1980 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2047 :
    @LE.le Real Real.instLE ec60404_4710_1_403 ec60404_4710_1_980 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_980 ec60404_4710_1_403 ec60404_4710_1_1276

private theorem ec60404_4710_1_2931 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_2915 j D R) → @LE.le Real Real.instLE x (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2933 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_2915 j D R) → @LE.le Real Real.instLE y (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2934 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2915 j D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2940 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2942 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2951 :
    ∀ (j D : Nat) (R x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_2915 j D R) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_2915 j D R)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_2915 j D R)) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_2915 j D R) (nat_lit 1048576)

private theorem ec60404_4710_1_2955 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2989 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_648 :=
  ec60404_4710_1_336 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548

private theorem ec60404_4710_1_3055 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_494 (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_3090 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 ec60404_4710_1_19 ec60404_4710_1_677 :=
  ec60404_4710_1_322 ec60404_4710_1_1429 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618

private theorem ec60404_4710_1_3093 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_637 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608

private theorem ec60404_4710_1_3096 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_631 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617

private theorem ec60404_4710_1_3249 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_323 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3253 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_281 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3256 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_274 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3411 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_148 (ec60404_4710_1_1250 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)

private theorem ec60404_4710_1_3516 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_148 (ec60404_4710_1_1043 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)

private theorem ec60404_4710_1_3538 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) d t :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_433 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3543 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_432 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3544 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_520 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3545 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_504 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3555 :
    ∀ (j D : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_3542 j D R) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_3542 j D R)

private theorem ec60404_4710_1_3565 :
    ∀ (j D : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_3542 j D R)

private theorem ec60404_4710_1_3652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 (nat_lit 1)) :=
  ec60404_4710_1_1615 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_4710_1_3090

private theorem ec60404_4710_1_3946 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_79 (ec60404_4710_1_1013 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)

private theorem ec60404_4710_1_3959 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_79 ec60404_4710_1_776 :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)

private theorem ec60404_4710_1_4298 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2933 j D R ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2934 j D R)

private theorem ec60404_4710_1_4299 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_1249 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2931 j D R ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2934 j D R)

private theorem ec60404_4710_1_4391 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 ec60404_4710_1_587 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_263 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)

private theorem ec60404_4710_1_4497 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_221 ec60404_4710_1_1368 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)

private theorem ec60404_4710_1_4597 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ (ec60404_4710_1_2951 j D R (ec60404_4710_1_940 j) (ec60404_4710_1_2931 j D R (ec60404_4710_1_992 j) (ec60404_4710_1_2025 D R) (ec60404_4710_1_4298 j D R))).1

private theorem ec60404_4710_1_4606 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_36 ec60404_4710_1_544 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R)

private theorem ec60404_4710_1_4703 :
    @LT.lt Real Real.instLT ec60404_4710_1_1091 ec60404_4710_1_357 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (Nat.add ec60404_4710_1_570 ec60404_4710_1_429) ec60404_4710_1_1091 ec60404_4710_1_357 (Nat.mul (nat_lit 10) ec60404_4710_1_465) (Nat.mul (nat_lit 7) ec60404_4710_1_347) (ec60404_4710_1_1635 ec60404_4710_1_1001 ec60404_4710_1_465 (nat_lit 10) (ec60404_4710_1_1598 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1672 ec60404_4710_1_232 ec60404_4710_1_347 (nat_lit 7) (ec60404_4710_1_1611 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1614 ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_570 ec60404_4710_1_429 (ec60404_4710_1_1672 ec60404_4710_1_1001 ec60404_4710_1_486 (nat_lit 100) (ec60404_4710_1_1611 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1635 ec60404_4710_1_232 ec60404_4710_1_279 (nat_lit 70) (ec60404_4710_1_1598 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_4710_1_4710 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 :=
  ec60404_4710_1_315 ec60404_4710_1_1402 ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1551) (ec60404_4710_1_1555 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1551 ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1551 ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1551 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1551) (ec60404_4710_1_1557 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_4710_1_1551 ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1551 ec60404_4710_1_232 ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1555 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989)) (ec60404_4710_1_1557 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) ec60404_4710_1_1276))

private theorem ec60404_4710_1_4718 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (Nat.add ec60404_4710_1_696 ec60404_4710_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 (nat_lit 0) (ec60404_4710_1_249 ec60404_4710_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1599) (ec60404_4710_1_1601 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1599 ec60404_4710_1_696 ec60404_4710_1_1016 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1599 ec60404_4710_1_462 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1599 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1599) (ec60404_4710_1_1602 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1599 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_506 ec60404_4710_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1599 ec60404_4710_1_232 ec60404_4710_1_280 (nat_lit 69) (ec60404_4710_1_1601 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1599 ec60404_4710_1_1001 ec60404_4710_1_457 (nat_lit 100) (ec60404_4710_1_1602 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_4710_1_4725 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 ec60404_4710_1_4718

private theorem ec60404_4710_1_4749 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec60404_4710_1_1001) :=
  ec60404_4710_1_709 ec60404_4710_1_1001 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec60404_4710_1_299 ec60404_4710_1_1429 ec60404_4710_1_1413 ec60404_4710_1_232 ec60404_4710_1_1059 ec60404_4710_1_320 ec60404_4710_1_650 ec60404_4710_1_3652 (ec60404_4710_1_1645 ec60404_4710_1_1001 ec60404_4710_1_479 (nat_lit 2) (ec60404_4710_1_1619 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1603 ec60404_4710_1_1092 ec60404_4710_1_708 Bool.true Bool.true (ec60404_4710_1_1636 ec60404_4710_1_1011 Bool.true (nat_lit 1) (ec60404_4710_1_1621 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_476 ec60404_4710_1_688 (ec60404_4710_1_1645 ec60404_4710_1_232 ec60404_4710_1_314 (nat_lit 69) (ec60404_4710_1_1619 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_4710_1_3090)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1603 ec60404_4710_1_1001 ec60404_4710_1_445 (nat_lit 100) (ec60404_4710_1_1615 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec60404_4710_1_1636 ec60404_4710_1_467 Bool.true (nat_lit 37) (ec60404_4710_1_1621 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1603) ec60404_4710_1_3652 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec60404_4710_1_4785 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1735 j) (ec60404_4710_1_712 ec60404_4710_1_1814) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1980 j)) (ec60404_4710_1_1972 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2013 j ec60404_4710_1_566 ec60404_4710_1_1814 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j)) ec60404_4710_1_1329) (ec60404_4710_1_2013 j ec60404_4710_1_855 ec60404_4710_1_1381 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_988 j) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (ec60404_4710_1_1040 j hj)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1980 j) (ec60404_4710_1_988 j) (ec60404_4710_1_807 j) ec60404_4710_1_718 ec60404_4710_1_1006 (ec60404_4710_1_1972 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1980 j) (ec60404_4710_1_133 j) ec60404_4710_1_501 ec60404_4710_1_551 ec60404_4710_1_500 (ec60404_4710_1_1968 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (ec60404_4710_1_1972 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j))) (ec60404_4710_1_773 j))))

private theorem ec60404_4710_1_4810 :
    ∀ (j D : Nat) (R : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_328 (ec60404_4710_1_3143 j D R) ec60404_4710_1_1297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) (nat_lit 0) ec60404_4710_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_3255 j D R)) (ec60404_4710_1_3253 j D R ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_3255 j D R) ec60404_4710_1_703 ec60404_4710_1_969 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_3255 j D R) ec60404_4710_1_410 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_3255 j D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_3255 j D R)) (ec60404_4710_1_3256 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4391 j D R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_3255 j D R) ec60404_4710_1_379 (ec60404_4710_1_2915 j D R) ec60404_4710_1_416 ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_3255 j D R) ec60404_4710_1_232 ec60404_4710_1_271 (nat_lit 1048576) (ec60404_4710_1_3253 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4391 j D R))) (ec60404_4710_1_3256 j D R ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)) (ec60404_4710_1_2951 j D R ec60404_4710_1_232 (ec60404_4710_1_2931 j D R ec60404_4710_1_378 ec60404_4710_1_1028 (ec60404_4710_1_4299 j D R))).1))

private theorem ec60404_4710_1_4813 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4810 j D R)

private theorem ec60404_4710_1_4820 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1678 j) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1916 j)) (ec60404_4710_1_1903 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1932 j ec60404_4710_1_734 ec60404_4710_1_1819 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_4785 j hj)) (ec60404_4710_1_1932 j ec60404_4710_1_855 ec60404_4710_1_1363 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 ec60404_4710_1_1954)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1916 j) (ec60404_4710_1_723 j) (ec60404_4710_1_880 j) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1916 j) (ec60404_4710_1_133 j) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1903 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_1903 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j))) (ec60404_4710_1_1915 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (ec60404_4710_1_353 j))))

private theorem ec60404_4710_1_4826 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_431 (ec60404_4710_1_3436 j D R) ec60404_4710_1_1914 ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) ec60404_4710_1_616 ec60404_4710_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_3542 j D R) ec60404_4710_1_232 ec60404_4710_1_420 (nat_lit 2097152) (ec60404_4710_1_3545 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_4710_1_4606 j D R))) (ec60404_4710_1_3543 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_3542 j D R) ec60404_4710_1_1158 ec60404_4710_1_1187 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_3542 j D R) ec60404_4710_1_1081 Bool.false (nat_lit 1048575) (ec60404_4710_1_3555 j D R ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_657 ec60404_4710_1_592 (ec60404_4710_1_3565 j D R ec60404_4710_1_232 ec60404_4710_1_414 (nat_lit 2) (ec60404_4710_1_3543 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_4710_1_4606 j D R))) (ec60404_4710_1_3545 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R)) ec60404_4710_1_2047)) (ec60404_4710_1_3555 j D R ec60404_4710_1_1021 (ec60404_4710_1_2915 j D R) ec60404_4710_1_794 ec60404_4710_1_719 (ec60404_4710_1_3565 j D R ec60404_4710_1_980 ec60404_4710_1_569 (nat_lit 1048576) (ec60404_4710_1_3543 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R))) (ec60404_4710_1_3545 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)) (ec60404_4710_1_2951 j D R ec60404_4710_1_980 (ec60404_4710_1_2933 j D R ec60404_4710_1_378 ec60404_4710_1_1028 (ec60404_4710_1_4299 j D R))).1))

private theorem ec60404_4710_1_4870 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1216 D R

private theorem ec60404_4710_1_4871 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4820 j hj

private theorem ec60404_4710_1_4895 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R)) ec60404_4710_1_152)) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_4904 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2942 j D R

private theorem ec60404_4710_1_4905 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4813 j D R

private theorem ec60404_4710_1_4909 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3055 j D R

private theorem ec60404_4710_1_4912 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2940 j D R

private theorem ec60404_4710_1_4927 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4826 j D R

private theorem ec60404_4710_1_4929 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2955 j D R

private theorem ec60404_4710_1_4931 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4597 j D R

private theorem ec60404_4710_1_4933 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4895 j D R z genericMarker).1

private theorem ec60404_4710_1_4951 :
    ∀ (z : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_4896 z)

private theorem ec60404_4710_1_4957 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z)

private theorem ec60404_4710_1_4959 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4928 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4928 z)).2.1

private theorem ec60404_4710_1_4966 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_111 z)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_4970 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False) → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_4948 z) ec60404_4710_1_384

private theorem ec60404_4710_1_4971 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_4710_1_232) :=
  fun (z : Nat) ↦ ec60404_4710_1_227 (ec60404_4710_1_4948 z) ec60404_4710_1_232

private theorem ec60404_4710_1_4982 :
    ∀ (z : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec60404_4710_1_111 z) ec60404_4710_1_173 (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_4984 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4982 z).2

private theorem ec60404_4710_1_4988 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4984 z).2.1

private theorem ec60404_4710_1_5004 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4982 z).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_5009 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5013 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_4990 j D R z) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_4990 j D R z)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_4990 j D R z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_4990 j D R z) (nat_lit 1048576)

private theorem ec60404_4710_1_5014 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5015 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5016 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5032 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_659 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5033 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) d t :=
  fun (z : Nat) ↦ ec60404_4710_1_547 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5034 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_449 (ec60404_4710_1_5029 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_593 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5035 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_643 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5038 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5041 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5042 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5045 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5046 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5054 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4896 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4896 z)).2.1 (ec60404_4710_1_5004 z)

private theorem ec60404_4710_1_5055 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_274 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5057 :
    ∀ (z : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → @LE.le Real Real.instLE (ec60404_4710_1_4980 z) ec60404_4710_1_1303) → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384) (ec60404_4710_1_4980 z) ec60404_4710_1_1303

private theorem ec60404_4710_1_5059 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_323 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5060 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_281 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5061 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1189 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_4710_1_1189) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5042 z ec60404_4710_1_1189 Bool.true (nat_lit 9)

private theorem ec60404_4710_1_5062 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23639500259332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23639500259332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23639500259332) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) d t :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z)

private theorem ec60404_4710_1_5063 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) ec60404_4710_1_295 (ec60404_4710_1_5053 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z)

private theorem ec60404_4710_1_5064 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23639500259332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23639500259332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23639500259332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_295 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z)

private theorem ec60404_4710_1_5066 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) d t :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z)

private theorem ec60404_4710_1_5067 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) ec60404_4710_1_341 (ec60404_4710_1_5052 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z)

private theorem ec60404_4710_1_5068 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) ec60404_4710_1_330 (ec60404_4710_1_5049 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z)

private theorem ec60404_4710_1_5069 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207935240973716217869107376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207935240973716217869107376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207935240973716217869107376) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) d t :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z)

private theorem ec60404_4710_1_5071 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360710320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360710320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360710320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) d t :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z)

private theorem ec60404_4710_1_5072 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207935240973716217869107376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207935240973716217869107376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207935240973716217869107376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_312 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z)

private theorem ec60404_4710_1_5073 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1252 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_937 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_1252 ec60404_4710_1_937) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_4710_1_5045 z ec60404_4710_1_1252 ec60404_4710_1_937 Bool.true Bool.true

private theorem ec60404_4710_1_5075 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) ec60404_4710_1_312 (ec60404_4710_1_5050 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z)

private theorem ec60404_4710_1_5076 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23639500259332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23639500259332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23639500259332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_295 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z)

private theorem ec60404_4710_1_5077 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360710320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360710320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360710320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_330 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z)

private theorem ec60404_4710_1_5078 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_341 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z)

private theorem ec60404_4710_1_5080 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360710320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360710320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360710320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_330 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z)

private theorem ec60404_4710_1_5081 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207935240973716217869107376) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207935240973716217869107376) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207935240973716217869107376) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_312 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z)

private theorem ec60404_4710_1_5082 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_341 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z)

private theorem ec60404_4710_1_5083 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5074 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5074 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5074 z)

private theorem ec60404_4710_1_5084 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5070 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5070 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5070 z)

private theorem ec60404_4710_1_5085 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5079 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5079 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5079 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5079 z)

private theorem ec60404_4710_1_5086 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5065 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5065 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5065 z)

private theorem ec60404_4710_1_5088 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5079 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5079 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5079 z)

private theorem ec60404_4710_1_5089 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5070 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5070 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5070 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5070 z)

private theorem ec60404_4710_1_5091 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ @id (ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z)) (@ec60404_4710_1_178 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R) z (ec60404_4710_1_4933 j D R z genericMarker).2)

private theorem ec60404_4710_1_5093 :
    ∀ (z n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5079 z) ec60404_4710_1_232 ec60404_4710_1_508 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5079 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_508) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5079 z) ec60404_4710_1_232 ec60404_4710_1_508

private theorem ec60404_4710_1_5094 :
    ∀ (z n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5070 z) ec60404_4710_1_232 ec60404_4710_1_473 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5070 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_473) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5070 z) ec60404_4710_1_232 ec60404_4710_1_473

private theorem ec60404_4710_1_5096 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)

private theorem ec60404_4710_1_5097 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) d t :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)

private theorem ec60404_4710_1_5099 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)

private theorem ec60404_4710_1_5100 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)

private theorem ec60404_4710_1_5101 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5098 j D R z)

private theorem ec60404_4710_1_5103 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 3) (ec60404_4710_1_111 z) (ec60404_4710_1_5091 j D R z genericMarker)

private theorem ec60404_4710_1_5108 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 2) (ec60404_4710_1_111 z) (ec60404_4710_1_5091 j D R z genericMarker)

private theorem ec60404_4710_1_5121 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4928 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 2) (ec60404_4710_1_4928 z) (ec60404_4710_1_5108 j D R z genericMarker)

private theorem ec60404_4710_1_5122 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 1) (ec60404_4710_1_4928 z) (ec60404_4710_1_5108 j D R z genericMarker)

private theorem ec60404_4710_1_5125 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_298 (ec60404_4710_1_5026 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z)

private theorem ec60404_4710_1_5128 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4984 z).1 (ec60404_4710_1_4912 j D R (ec60404_4710_1_111 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_5103 j D R z genericMarker))

private theorem ec60404_4710_1_5129 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ (ec60404_4710_1_5013 j D R z (ec60404_4710_1_4896 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4918 j D R) (ec60404_4710_1_4953 z) (ec60404_4710_1_5009 j D R z))).1

private theorem ec60404_4710_1_5130 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_100 (ec60404_4710_1_5024 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_263 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z)

private theorem ec60404_4710_1_5131 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) ec60404_4710_1_154 (ec60404_4710_1_4968 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5066 z ec60404_4710_1_154 (ec60404_4710_1_4948 z) (ec60404_4710_1_4968 z) (ec60404_4710_1_5067 z)

private theorem ec60404_4710_1_5132 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) ec60404_4710_1_155 (ec60404_4710_1_4998 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5071 z ec60404_4710_1_155 (ec60404_4710_1_4928 z) (ec60404_4710_1_4998 z) (ec60404_4710_1_5068 z)

private theorem ec60404_4710_1_5133 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) ec60404_4710_1_211 (ec60404_4710_1_4992 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5069 z ec60404_4710_1_211 (ec60404_4710_1_4928 z) (ec60404_4710_1_4992 z) (ec60404_4710_1_5075 z)

private theorem ec60404_4710_1_5134 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) ec60404_4710_1_192 (ec60404_4710_1_4973 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5062 z ec60404_4710_1_192 (ec60404_4710_1_4958 z) (ec60404_4710_1_4973 z) (ec60404_4710_1_5063 z)

private theorem ec60404_4710_1_5136 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4980 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 0) (ec60404_4710_1_4980 z) (ec60404_4710_1_4929 j D R (nat_lit 0) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5139 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4912 j D R (ec60404_4710_1_4948 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_4904 j D R (nat_lit 1) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5141 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4959 z (ec60404_4710_1_4957 z (ec60404_4710_1_4912 j D R (ec60404_4710_1_4928 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_5121 j D R z genericMarker)))

private theorem ec60404_4710_1_5142 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_209 (ec60404_4710_1_5028 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5097 j D R z ec60404_4710_1_209 (ec60404_4710_1_4896 z) (ec60404_4710_1_5028 j D R z) (ec60404_4710_1_5099 j D R z)

private theorem ec60404_4710_1_5143 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_188 (ec60404_4710_1_5020 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)

private theorem ec60404_4710_1_5145 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) ec60404_4710_1_97 ec60404_4710_1_612 :=
  fun (z : Nat) ↦ ec60404_4710_1_5066 z ec60404_4710_1_97 (ec60404_4710_1_4928 z) ec60404_4710_1_612 (ec60404_4710_1_5131 z)

private theorem ec60404_4710_1_5146 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) ec60404_4710_1_88 ec60404_4710_1_603 :=
  fun (z : Nat) ↦ ec60404_4710_1_5062 z ec60404_4710_1_88 (ec60404_4710_1_4896 z) ec60404_4710_1_603 (ec60404_4710_1_5134 z)

private theorem ec60404_4710_1_5148 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) ec60404_4710_1_103 ec60404_4710_1_581 :=
  fun (z : Nat) ↦ ec60404_4710_1_5069 z ec60404_4710_1_103 (ec60404_4710_1_4958 z) ec60404_4710_1_581 (ec60404_4710_1_5133 z)

private theorem ec60404_4710_1_5149 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) ec60404_4710_1_25 ec60404_4710_1_604 :=
  fun (z : Nat) ↦ ec60404_4710_1_5071 z ec60404_4710_1_25 (ec60404_4710_1_4958 z) ec60404_4710_1_604 (ec60404_4710_1_5132 z)

private theorem ec60404_4710_1_5150 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_117 (ec60404_4710_1_5003 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

private theorem ec60404_4710_1_5151 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 ec60404_4710_1_117) :=
  fun (z : Nat) ↦ ec60404_4710_1_5032 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

private theorem ec60404_4710_1_5152 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_110 ec60404_4710_1_574 :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5097 j D R z ec60404_4710_1_110 (ec60404_4710_1_4990 j D R z) ec60404_4710_1_574 (ec60404_4710_1_5142 j D R z)

private theorem ec60404_4710_1_5154 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_295 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_4710_1_5076 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23639500259332)) (ec60404_4710_1_5146 z)

private theorem ec60404_4710_1_5155 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_341 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_4710_1_5082 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec60404_4710_1_5145 z)

private theorem ec60404_4710_1_5158 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ (nat_lit 20971071)) ec60404_4710_1_809) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5042 z ec60404_4710_1_809 Bool.true (nat_lit 20971071) (ec60404_4710_1_5046 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5030 z)) (ec60404_4710_1_5151 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_5163 :
    ∀ (z : Nat), @LT.lt Real Real.instLT ec60404_4710_1_393 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_859 ec60404_4710_1_645) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5046 z ec60404_4710_1_393 (ec60404_4710_1_4980 z) ec60404_4710_1_859 ec60404_4710_1_645 (ec60404_4710_1_5038 z ec60404_4710_1_232 ec60404_4710_1_756 (nat_lit 2097152) (ec60404_4710_1_5035 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z))) (ec60404_4710_1_5032 z (nat_lit 1) (ec60404_4710_1_4980 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5150 z))

private theorem ec60404_4710_1_5164 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) ec60404_4710_1_2886 Bool.true → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_654 (ec60404_4710_1_5029 z) ec60404_4710_1_2886 ec60404_4710_1_1303 (ec60404_4710_1_4980 z) ec60404_4710_1_1379 ec60404_4710_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5030 z) ec60404_4710_1_364 ec60404_4710_1_1069 ec60404_4710_1_812 ec60404_4710_1_986 (ec60404_4710_1_5032 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)) (ec60404_4710_1_5041 z ec60404_4710_1_1001 ec60404_4710_1_904 (nat_lit 64) (ec60404_4710_1_5032 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z)))) (ec60404_4710_1_5035 z (nat_lit 1) (ec60404_4710_1_4980 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5150 z)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_5165 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1748 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_2057 ec60404_4710_1_1748) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_4710_1_5045 z ec60404_4710_1_2057 ec60404_4710_1_1748 Bool.true Bool.true (ec60404_4710_1_5045 z ec60404_4710_1_994 ec60404_4710_1_1466 Bool.false Bool.true (ec60404_4710_1_5042 z ec60404_4710_1_930 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5030 z) ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_810 (nat_lit 0) (ec60404_4710_1_5035 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5030 z)) ec60404_4710_1_700)) (ec60404_4710_1_5042 z ec60404_4710_1_1399 Bool.true (nat_lit 63) (ec60404_4710_1_5046 z ec60404_4710_1_1091 ec60404_4710_1_357 ec60404_4710_1_970 ec60404_4710_1_818 (ec60404_4710_1_5038 z ec60404_4710_1_1001 ec60404_4710_1_911 (nat_lit 10) (ec60404_4710_1_5035 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z))) (ec60404_4710_1_5041 z ec60404_4710_1_232 ec60404_4710_1_748 (nat_lit 7) (ec60404_4710_1_5151 z)) ec60404_4710_1_4703)))

private theorem ec60404_4710_1_5167 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_328 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_1355 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) (nat_lit 0) ec60404_4710_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5058 j D R z)) (ec60404_4710_1_5060 j D R z (nat_lit 1) (ec60404_4710_1_4990 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5130 j D R z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5058 j D R z) ec60404_4710_1_801 ec60404_4710_1_974 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5058 j D R z) ec60404_4710_1_670 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5058 j D R z) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4926 j D R) (nat_lit 0) ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5058 j D R z)) (ec60404_4710_1_5055 j D R z ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z)) (ec60404_4710_1_4810 j D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5058 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4926 j D R)) (ec60404_4710_1_4990 j D R z) ec60404_4710_1_557 ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5058 j D R z) (ec60404_4710_1_4926 j D R) ec60404_4710_1_439 (nat_lit 1048576) (ec60404_4710_1_5060 j D R z ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z))) (ec60404_4710_1_5055 j D R z (nat_lit 1) (ec60404_4710_1_4990 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5130 j D R z)) (ec60404_4710_1_5013 j D R z (ec60404_4710_1_4926 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4918 j D R) (ec60404_4710_1_4953 z) (ec60404_4710_1_5009 j D R z))).1)))

private theorem ec60404_4710_1_5168 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4970 z (ec60404_4710_1_5057 z (ec60404_4710_1_4971 z (ec60404_4710_1_5139 j D R z genericMarker)) (ec60404_4710_1_5164 z (ec60404_4710_1_5165 z (ec60404_4710_1_5073 z (ec60404_4710_1_5061 z (ec60404_4710_1_5163 z (ec60404_4710_1_4909 j D R (ec60404_4710_1_4980 z) (ec60404_4710_1_4927 j D R) (ec60404_4710_1_5136 j D R z genericMarker)))) (ec60404_4710_1_5158 z)))))

private theorem ec60404_4710_1_5180 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5191 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4871 j hj

private theorem ec60404_4710_1_5217 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.2.1

private theorem ec60404_4710_1_5218 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).1

private theorem ec60404_4710_1_5219 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_4710_1_923 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5226 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4931 j D R

private theorem ec60404_4710_1_5227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_5233 :
    ∀ (m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5236 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec60404_4710_1_923 m) ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec60404_4710_1_923 m) ec60404_4710_1_197

private theorem ec60404_4710_1_5244 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.1 ec60404_4710_1_4710

private theorem ec60404_4710_1_5251 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5227 j D R z m genericMarker).1

private theorem ec60404_4710_1_5252 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5256 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m ec60404_4710_1_525

private theorem ec60404_4710_1_5259 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5167 j D R z

private theorem ec60404_4710_1_5261 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5014 j D R z

private theorem ec60404_4710_1_5264 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5015 j D R z

private theorem ec60404_4710_1_5265 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_209 (ec60404_4710_1_5028 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5142 j D R z

private theorem ec60404_4710_1_5268 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5129 j D R z

private theorem ec60404_4710_1_5270 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_110 ec60404_4710_1_574 :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5152 j D R z

private theorem ec60404_4710_1_5276 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5096 j D R z

private theorem ec60404_4710_1_5286 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5099 j D R z

private theorem ec60404_4710_1_5287 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5100 j D R z

private theorem ec60404_4710_1_5289 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5101 j D R z

private theorem ec60404_4710_1_5293 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5016 j D R z

private theorem ec60404_4710_1_5294 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5242 m)) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_5242 m)).1

private theorem ec60404_4710_1_5295 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5256 m).1

private theorem ec60404_4710_1_5298 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5103 j D R z genericMarker

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5313 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5141 j D R z genericMarker

private theorem ec60404_4710_1_5322 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4928 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5121 j D R z genericMarker

private theorem ec60404_4710_1_5326 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5168 j D R z genericMarker

private theorem ec60404_4710_1_5330 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5128 j D R z genericMarker

private theorem ec60404_4710_1_5336 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m)

private theorem ec60404_4710_1_5342 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))))))))) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5256 m).2.2.2.2

private theorem ec60404_4710_1_5352 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5231 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5231 m)).2.1

private theorem ec60404_4710_1_5356 :
    ∀ (j m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))))))))))))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_936 j (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5367 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_5213 m)

private theorem ec60404_4710_1_5369 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5367 m).1

private theorem ec60404_4710_1_5376 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LT.lt Real Real.instLT (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5328 m) → @LE.le Real Real.instLE (ec60404_4710_1_5328 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)))))))))))))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_4951 z (ec60404_4710_1_5328 m)

private theorem ec60404_4710_1_5388 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_4710_1_5344 m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5344 m)

private theorem ec60404_4710_1_5400 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m)

private theorem ec60404_4710_1_5406 :
    ∀ (z m : Nat), @Eq Real (@Neg.neg Real Real.instNeg (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5364 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec60404_4710_1_5364 z m)

private theorem ec60404_4710_1_5407 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_4710_1_5344 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5388 m).1

private theorem ec60404_4710_1_5408 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5388 m).2

private theorem ec60404_4710_1_5409 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m)

private theorem ec60404_4710_1_5410 :
    ∀ (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg Real Real.instNeg (ec60404_4710_1_5364 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5364 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec60404_4710_1_5364 z m)

private theorem ec60404_4710_1_5421 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5321 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5321 m)).2.1

private theorem ec60404_4710_1_5427 :
    ∀ (z m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)))))))))) :=
  fun (z m : Nat) ↦ (ec60404_4710_1_4951 z (ec60404_4710_1_5290 m)).2.2.2.2

private theorem ec60404_4710_1_5432 :
    ∀ (j m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5436 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_4870 D R (ec60404_4710_1_5296 j m)).2

private theorem ec60404_4710_1_5437 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5213 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5213 m)).2.1 (ec60404_4710_1_5218 m)

private theorem ec60404_4710_1_5450 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5224 m) → @LE.le Real Real.instLE (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5232 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m)

private theorem ec60404_4710_1_5464 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5342 m).2.2.2.2.2.2.1

private theorem ec60404_4710_1_5465 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5436 j D R m).2.1

private theorem ec60404_4710_1_5466 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (ec60404_4710_1_5356 j m).1 (ec60404_4710_1_5191 j hj)

private theorem ec60404_4710_1_5468 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5290 m) ec60404_4710_1_1045) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5290 m) ec60404_4710_1_1045 Bool.false (nat_lit 1) (nat_lit 4) ec60404_4710_1_1139

private theorem ec60404_4710_1_5472 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5232 m) → @LE.le Real Real.instLE (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5257 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m)

private theorem ec60404_4710_1_5491 :
    ∀ (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5444 z m))) (ec60404_4710_1_5444 z m) :=
  fun (z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5444 z m)).2

private theorem ec60404_4710_1_5499 :
    ∀ (m : Nat) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m) → @LE.le Real Real.instLE (ec60404_4710_1_5446 m) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m)

private theorem ec60404_4710_1_5500 :
    ∀ (m : Nat) (y : Real), @LE.le Real Real.instLE (ec60404_4710_1_5446 m) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5446 m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5446 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec60404_4710_1_5446 m)

private theorem ec60404_4710_1_5509 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j m : Nat) ↦ (ec60404_4710_1_5356 j m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5511 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) (ec60404_4710_1_5217 m)

private theorem ec60404_4710_1_5547 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5548 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5390 m) ec60404_4710_1_1411) (ec60404_4710_1_5390 m) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5390 m) ec60404_4710_1_1411 Bool.false (nat_lit 1) (nat_lit 2) ec60404_4710_1_1487

private theorem ec60404_4710_1_5550 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5562 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_259 (ec60404_4710_1_5520 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5568 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5581 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5592 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5544 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5602 :
    ∀ (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5487 z m)) :=
  fun (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false tiny (ec60404_4710_1_5487 z m) ht' ht

private theorem ec60404_4710_1_5611 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m))) :=
  fun (j m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5296 j m)).2.2.1

private theorem ec60404_4710_1_5620 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)

private theorem ec60404_4710_1_5631 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175961141252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175961141252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_150 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)

private theorem ec60404_4710_1_5634 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175961141252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175961141252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_150 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)

private theorem ec60404_4710_1_5635 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_5639 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5224 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5224 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5224 m)).2.1 ((ec60404_4710_1_5342 m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1 ec60404_4710_1_4725)

private theorem ec60404_4710_1_5642 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5612 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5612 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5612 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5612 z m)

private theorem ec60404_4710_1_5646 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_995 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_5244 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5653 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) (ec60404_4710_1_5409 m)

private theorem ec60404_4710_1_5661 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) ec60404_4710_1_292 (ec60404_4710_1_5618 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m)

private theorem ec60404_4710_1_5663 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887866183684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887866183684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887866183684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m)

private theorem ec60404_4710_1_5665 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887866183684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887866183684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887866183684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_292 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m)

private theorem ec60404_4710_1_5673 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887866183684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887866183684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887866183684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_292 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m)

private theorem ec60404_4710_1_5685 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5662 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5662 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5662 m)

private theorem ec60404_4710_1_5687 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5662 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5662 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5662 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5662 m)

private theorem ec60404_4710_1_5696 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5707 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_352 (ec60404_4710_1_5700 m)

private theorem ec60404_4710_1_5708 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) ec60404_4710_1_148 (ec60404_4710_1_5700 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_276 (ec60404_4710_1_5700 m)

private theorem ec60404_4710_1_5710 :
    ∀ (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5662 m) ec60404_4710_1_232 ec60404_4710_1_484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5662 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_484) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5662 m) ec60404_4710_1_232 ec60404_4710_1_484

private theorem ec60404_4710_1_5712 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_349 (ec60404_4710_1_5700 m)

private theorem ec60404_4710_1_5714 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) ec60404_4710_1_288 (ec60404_4710_1_5688 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m)

private theorem ec60404_4710_1_5716 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1624493781876781802061828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1624493781876781802061828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1624493781876781802061828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_288 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m)

private theorem ec60404_4710_1_5718 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1624493781876781802061828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1624493781876781802061828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1624493781876781802061828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m)

private theorem ec60404_4710_1_5722 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1624493781876781802061828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1624493781876781802061828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1624493781876781802061828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_288 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m)

private theorem ec60404_4710_1_5727 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5721 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5721 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5721 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5721 m)

private theorem ec60404_4710_1_5731 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m)) (@ec60404_4710_1_178 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z) m (ec60404_4710_1_5251 j D R z m genericMarker).2)

private theorem ec60404_4710_1_5735 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5721 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5721 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5721 m)

private theorem ec60404_4710_1_5743 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec60404_4710_1_5290 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_5360 m) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 3) (ec60404_4710_1_5468 m)

private theorem ec60404_4710_1_5746 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_491 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)

private theorem ec60404_4710_1_5751 :
    ∀ (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5721 m) ec60404_4710_1_232 ec60404_4710_1_428 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5721 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_428) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5721 m) ec60404_4710_1_232 ec60404_4710_1_428

private theorem ec60404_4710_1_5753 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_491 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)

private theorem ec60404_4710_1_5754 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)

private theorem ec60404_4710_1_5756 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) d t :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)

private theorem ec60404_4710_1_5758 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_196 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)

private theorem ec60404_4710_1_5763 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5750 z m)

private theorem ec60404_4710_1_5765 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)

private theorem ec60404_4710_1_5766 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_196 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)

private theorem ec60404_4710_1_5767 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5750 z m)

private theorem ec60404_4710_1_5771 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5762 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5762 z m)

private theorem ec60404_4710_1_5772 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887861727244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887861727244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_441 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m)

private theorem ec60404_4710_1_5774 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887861727244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887861727244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_441 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m)

private theorem ec60404_4710_1_5778 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887861727244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887861727244) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m)

private theorem ec60404_4710_1_5779 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) ec60404_4710_1_583 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232)) (Nat.mul n ec60404_4710_1_583) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5750 z m) ec60404_4710_1_232 ec60404_4710_1_583

private theorem ec60404_4710_1_5781 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) ec60404_4710_1_441 (ec60404_4710_1_5749 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m)

private theorem ec60404_4710_1_5782 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5780 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5780 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5780 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5780 m)

private theorem ec60404_4710_1_5785 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5780 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5780 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5780 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5780 m)

private theorem ec60404_4710_1_5793 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)

private theorem ec60404_4710_1_5796 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_267 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)

private theorem ec60404_4710_1_5797 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_267 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)

private theorem ec60404_4710_1_5798 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) d t :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)

private theorem ec60404_4710_1_5804 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 2) (ec60404_4710_1_111 m) (ec60404_4710_1_5731 j D R z m genericMarker)

private theorem ec60404_4710_1_5805 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5790 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5790 z m)

private theorem ec60404_4710_1_5806 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5790 z m)

private theorem ec60404_4710_1_5813 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) ec60404_4710_1_232 ec60404_4710_1_517 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_517) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5790 z m) ec60404_4710_1_232 ec60404_4710_1_517

private theorem ec60404_4710_1_5818 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5724 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5724 j D R m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5724 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5724 j D R m) → @LE.le Real Real.instLE (ec60404_4710_1_5724 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5724 j D R m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5724 j D R m))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5432 j m (ec60404_4710_1_5724 j D R m)).2.2.2.2.2

private theorem ec60404_4710_1_5832 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → @LE.le Real Real.instLE (ec60404_4710_1_5795 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE tiny (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5795 j D R m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE tiny (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5795 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → @LE.le Real Real.instLE tiny (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5795 j D R m) → @LE.le Real Real.instLE (ec60404_4710_1_5795 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5795 j D R m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5795 j D R m))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false tiny (ec60404_4710_1_5795 j D R m)).2.2.2.2.2

private theorem ec60404_4710_1_5867 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_148 (ec60404_4710_1_5503 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)

private theorem ec60404_4710_1_5874 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 1) (ec60404_4710_1_5231 m) (ec60404_4710_1_5804 j D R z m genericMarker)

private theorem ec60404_4710_1_5884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5261 j D R z (ec60404_4710_1_111 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 3) (ec60404_4710_1_111 m) (ec60404_4710_1_5731 j D R z m genericMarker))

private theorem ec60404_4710_1_5889 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) ec60404_4710_1_56 ec60404_4710_1_571 :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) ec60404_4710_1_56 (ec60404_4710_1_5444 z m) ec60404_4710_1_571 (ec60404_4710_1_5620 z m)

private theorem ec60404_4710_1_5905 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5446 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5390 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec60404_4710_1_5446 m) (ec60404_4710_1_5390 m) Bool.false (nat_lit 1) (nat_lit 2) (ec60404_4710_1_5548 m) (@Eq.refl Bool Bool.true)).1 (ec60404_4710_1_5407 m)

private theorem ec60404_4710_1_5924 :
    ∀ (z m : Nat), @Eq Real (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5387 z m)) (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_5926 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5295 m (ec60404_4710_1_5884 j D R z m genericMarker) ec60404_4710_1_4718

private theorem ec60404_4710_1_5941 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) ec60404_4710_1_206 (ec60404_4710_1_5385 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5663 m ec60404_4710_1_206 (ec60404_4710_1_5321 m) (ec60404_4710_1_5385 m) (ec60404_4710_1_5661 m)

private theorem ec60404_4710_1_5974 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5464 m (ec60404_4710_1_5926 j D R z m genericMarker)

private theorem ec60404_4710_1_5998 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) ec60404_4710_1_153 (ec60404_4710_1_5447 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5718 m ec60404_4710_1_153 (ec60404_4710_1_5382 m) (ec60404_4710_1_5447 m) (ec60404_4710_1_5714 m)

private theorem ec60404_4710_1_6003 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_79 (ec60404_4710_1_5373 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)

private theorem ec60404_4710_1_6006 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_5700 m) ec60404_4710_1_79 (ec60404_4710_1_5484 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_336 (ec60404_4710_1_5700 m) ec60404_4710_1_79 (ec60404_4710_1_5446 m) (ec60404_4710_1_5484 m) (ec60404_4710_1_5708 m)

private theorem ec60404_4710_1_6008 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_5382 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5264 j D R z (nat_lit 0) (ec60404_4710_1_5382 m) (ec60404_4710_1_5293 j D R z (nat_lit 0) (ec60404_4710_1_5321 m) (ec60404_4710_1_5874 j D R z m genericMarker))

private theorem ec60404_4710_1_6020 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5352 m (ec60404_4710_1_5336 m (ec60404_4710_1_5261 j D R z (ec60404_4710_1_5231 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 2) (ec60404_4710_1_5231 m) (ec60404_4710_1_5804 j D R z m genericMarker))))

private theorem ec60404_4710_1_6022 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5369 m (ec60404_4710_1_5884 j D R z m genericMarker) (ec60404_4710_1_5646 m)

private theorem ec60404_4710_1_6033 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_308 (ec60404_4710_1_5501 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5756 z m ec60404_4710_1_308 (ec60404_4710_1_5411 z m) (ec60404_4710_1_5501 z m) (ec60404_4710_1_5754 z m)

private theorem ec60404_4710_1_6045 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) ec60404_4710_1_41 (ec60404_4710_1_5579 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) ec60404_4710_1_41 (ec60404_4710_1_5364 z m) (ec60404_4710_1_5579 z m) (ec60404_4710_1_5765 z m)

private theorem ec60404_4710_1_6050 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) ec60404_4710_1_118 ec60404_4710_1_642 :=
  fun (m : Nat) ↦ ec60404_4710_1_5663 m ec60404_4710_1_118 (ec60404_4710_1_5231 m) ec60404_4710_1_642 (ec60404_4710_1_5941 m)

private theorem ec60404_4710_1_6060 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) ec60404_4710_1_300 (ec60404_4710_1_5650 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5778 m ec60404_4710_1_300 (ec60404_4710_1_5257 m) (ec60404_4710_1_5650 m) (ec60404_4710_1_5781 m)

private theorem ec60404_4710_1_6064 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5376 z m).1 (ec60404_4710_1_5330 j D R z genericMarker) (ec60404_4710_1_6022 j D R z m genericMarker_1)

private theorem ec60404_4710_1_6073 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5421 m (ec60404_4710_1_5400 m (ec60404_4710_1_5261 j D R z (ec60404_4710_1_5321 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 1) (ec60404_4710_1_5321 m) (ec60404_4710_1_5874 j D R z m genericMarker))))

private theorem ec60404_4710_1_6082 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) ec60404_4710_1_218 (ec60404_4710_1_5559 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5798 z m ec60404_4710_1_218 (ec60404_4710_1_5506 z m) (ec60404_4710_1_5559 z m) (ec60404_4710_1_5793 z m)

private theorem ec60404_4710_1_6125 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) ec60404_4710_1_7 ec60404_4710_1_664 :=
  fun (m : Nat) ↦ ec60404_4710_1_5718 m ec60404_4710_1_7 (ec60404_4710_1_5321 m) ec60404_4710_1_664 (ec60404_4710_1_5998 m)

private theorem ec60404_4710_1_6142 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_292 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_4710_1_5665 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106462824489076771887866183684)) (ec60404_4710_1_6050 m)

private theorem ec60404_4710_1_6175 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_185 (ec60404_4710_1_4994 z) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5756 z m ec60404_4710_1_185 (ec60404_4710_1_5353 m) (ec60404_4710_1_4994 z) (ec60404_4710_1_6033 z m)

private theorem ec60404_4710_1_6223 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_288 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_4710_1_5716 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1624493781876781802061828)) (ec60404_4710_1_6125 m)

private theorem ec60404_4710_1_6230 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) ec60404_4710_1_171 (ec60404_4710_1_5374 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5778 m ec60404_4710_1_171 (ec60404_4710_1_5395 m) (ec60404_4710_1_5374 m) (ec60404_4710_1_6060 m)

private theorem ec60404_4710_1_6237 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) ec60404_4710_1_63 ec60404_4710_1_550 :=
  fun (z m : Nat) ↦ ec60404_4710_1_5798 z m ec60404_4710_1_63 (ec60404_4710_1_5444 z m) ec60404_4710_1_550 (ec60404_4710_1_6082 z m)

private theorem ec60404_4710_1_6248 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_126 ec60404_4710_1_633 :=
  fun (z m : Nat) ↦ ec60404_4710_1_5756 z m ec60404_4710_1_126 (ec60404_4710_1_4958 z) ec60404_4710_1_633 (ec60404_4710_1_6175 z m)

private theorem ec60404_4710_1_6339 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) ec60404_4710_1_48 ec60404_4710_1_620 :=
  fun (m : Nat) ↦ ec60404_4710_1_5778 m ec60404_4710_1_48 (ec60404_4710_1_5231 m) ec60404_4710_1_620 (ec60404_4710_1_6230 m)

private theorem ec60404_4710_1_6343 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_267 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5797 z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6990774909668588788497175965597700)) (ec60404_4710_1_6237 z m)

private theorem ec60404_4710_1_6382 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_491 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5753 z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106670759730050488105730834444)) (ec60404_4710_1_6248 z m)

private theorem ec60404_4710_1_6632 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)

private theorem ec60404_4710_1_6633 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)

private theorem ec60404_4710_1_6634 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)

private theorem ec60404_4710_1_6635 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)

private theorem ec60404_4710_1_6636 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6637 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6638 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6639 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6640 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6641 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6642 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6643 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6644 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6645 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6646 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6631 j D R z m tiny)

private theorem ec60404_4710_1_6648 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_232 ec60404_4710_1_2656 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_2656) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6637 j D R z m tiny ec60404_4710_1_232 ec60404_4710_1_2656

private theorem ec60404_4710_1_6649 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5213 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5213 m) y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5213 m)

private theorem ec60404_4710_1_6686 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_422 (ec60404_4710_1_5520 m) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5544 m)) (ec60404_4710_1_5568 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5581 m ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5218 m)) (ec60404_4710_1_5581 m ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)) ec60404_4710_1_1954) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5544 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5544 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_5568 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5568 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m))) (ec60404_4710_1_5550 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (ec60404_4710_1_5236 m))))

private theorem ec60404_4710_1_6687 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5466 j hj m (ec60404_4710_1_6686 m)

private theorem ec60404_4710_1_6688 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_315 (ec60404_4710_1_5700 m) ec60404_4710_1_1229 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5446 m) (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5705 m)) (ec60404_4710_1_5707 m ec60404_4710_1_79 (ec60404_4710_1_5446 m) (ec60404_4710_1_5484 m) (ec60404_4710_1_5708 m)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5705 m) ec60404_4710_1_450 ec60404_4710_1_951 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5705 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5390 m) (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5705 m)) (ec60404_4710_1_5712 m (nat_lit 1) (ec60404_4710_1_5390 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6006 m)) (ec60404_4710_1_5407 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5705 m) (ec60404_4710_1_5390 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_5446 m)) ec60404_4710_1_329 ec60404_4710_1_682 (ec60404_4710_1_5707 m (nat_lit 1) (ec60404_4710_1_5390 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6006 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5705 m) (ec60404_4710_1_5446 m) ec60404_4710_1_413 (nat_lit 2) (ec60404_4710_1_5712 m ec60404_4710_1_79 (ec60404_4710_1_5446 m) (ec60404_4710_1_5484 m) (ec60404_4710_1_5708 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_5446 m) (ec60404_4710_1_5390 m) Bool.false (nat_lit 1) (nat_lit 1) (ec60404_4710_1_5548 m))))

private theorem ec60404_4710_1_6691 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5509 j m (ec60404_4710_1_6687 j hj m)

private theorem ec60404_4710_1_6752 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2607 (ec60404_4710_1_6629 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2607 ec60404_4710_1_382 (ec60404_4710_1_6629 j D R z m tiny) (ec60404_4710_1_6633 j D R z m tiny)

private theorem ec60404_4710_1_6815 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2581 (ec60404_4710_1_6627 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2581 (ec60404_4710_1_5257 m) (ec60404_4710_1_6627 j D R z m tiny) (ec60404_4710_1_6752 j D R z m tiny)

private theorem ec60404_4710_1_6872 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2553 (ec60404_4710_1_6600 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2553 (ec60404_4710_1_5502 m) (ec60404_4710_1_6600 j D R z m tiny) (ec60404_4710_1_6815 j D R z m tiny)

private theorem ec60404_4710_1_6921 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5213 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_2523) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2523 (ec60404_4710_1_5213 m) (ec60404_4710_1_6599 j D R z m tiny) (ec60404_4710_1_6872 j D R z m tiny)

private theorem ec60404_4710_1_6922 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2523 (ec60404_4710_1_6599 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2523 (ec60404_4710_1_5213 m) (ec60404_4710_1_6599 j D R z m tiny) (ec60404_4710_1_6872 j D R z m tiny)

private theorem ec60404_4710_1_6974 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2504 (ec60404_4710_1_6595 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2504 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6595 j D R z m tiny) (ec60404_4710_1_6922 j D R z m tiny)

private theorem ec60404_4710_1_6996 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2449 (ec60404_4710_1_6572 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2449 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6572 j D R z m tiny) (ec60404_4710_1_6974 j D R z m tiny)

private theorem ec60404_4710_1_7012 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2412 (ec60404_4710_1_6567 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2412 (ec60404_4710_1_5347 m) (ec60404_4710_1_6567 j D R z m tiny) (ec60404_4710_1_6996 j D R z m tiny)

private theorem ec60404_4710_1_7026 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2360 (ec60404_4710_1_6564 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2360 (ec60404_4710_1_940 j) (ec60404_4710_1_6564 j D R z m tiny) (ec60404_4710_1_7012 j D R z m tiny)

private theorem ec60404_4710_1_7043 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2325 (ec60404_4710_1_6540 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2325 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6540 j D R z m tiny) (ec60404_4710_1_7026 j D R z m tiny)

private theorem ec60404_4710_1_7055 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2279 (ec60404_4710_1_6536 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2279 (ec60404_4710_1_5284 m) (ec60404_4710_1_6536 j D R z m tiny) (ec60404_4710_1_7043 j D R z m tiny)

private theorem ec60404_4710_1_7063 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5328 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_2222) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2222 (ec60404_4710_1_5328 m) (ec60404_4710_1_6532 j D R z m tiny) (ec60404_4710_1_7055 j D R z m tiny)

private theorem ec60404_4710_1_7064 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2222 (ec60404_4710_1_6532 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2222 (ec60404_4710_1_5328 m) (ec60404_4710_1_6532 j D R z m tiny) (ec60404_4710_1_7055 j D R z m tiny)

private theorem ec60404_4710_1_7146 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5479 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_2196) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2196 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6525 j D R z m tiny) (ec60404_4710_1_7064 j D R z m tiny)

private theorem ec60404_4710_1_7147 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2196 (ec60404_4710_1_6525 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2196 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6525 j D R z m tiny) (ec60404_4710_1_7064 j D R z m tiny)

private theorem ec60404_4710_1_7148 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5479 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_2196) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2196 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6525 j D R z m tiny) (ec60404_4710_1_7064 j D R z m tiny)

private theorem ec60404_4710_1_7204 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5478 j D R m) ec60404_4710_1_3634 → @Eq Real (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_5478 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3502 ec60404_4710_1_3634) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_5478 j D R m) ec60404_4710_1_3502 ec60404_4710_1_3634 (ec60404_4710_1_7148 j D R z m tiny)

private theorem ec60404_4710_1_7234 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2146 (ec60404_4710_1_6515 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2146 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6515 j D R z m tiny) (ec60404_4710_1_7147 j D R z m tiny)

private theorem ec60404_4710_1_7235 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5604 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_2146) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2146 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6515 j D R z m tiny) (ec60404_4710_1_7147 j D R z m tiny)

private theorem ec60404_4710_1_7236 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5604 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_2146) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2146 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6515 j D R z m tiny) (ec60404_4710_1_7147 j D R z m tiny)

private theorem ec60404_4710_1_7277 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5479 j D R m) ec60404_4710_1_3504 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5604 j m) (ec60404_4710_1_5479 j D R m)) (Nat.add ec60404_4710_1_3473 ec60404_4710_1_3504) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5604 j m) (ec60404_4710_1_5479 j D R m) ec60404_4710_1_3473 ec60404_4710_1_3504 (ec60404_4710_1_7235 j D R z m tiny)

private theorem ec60404_4710_1_7280 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5616 j m) ec60404_4710_1_3617 → @Eq Real (ec60404_4710_1_5604 j m) (ec60404_4710_1_5616 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3487 ec60404_4710_1_3617) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5604 j m) (ec60404_4710_1_5616 j m) ec60404_4710_1_3487 ec60404_4710_1_3617 (ec60404_4710_1_7236 j D R z m tiny)

private theorem ec60404_4710_1_7294 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5363 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_2133) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2133 (ec60404_4710_1_5363 j m) (ec60404_4710_1_6508 j D R z m tiny) (ec60404_4710_1_7234 j D R z m tiny)

private theorem ec60404_4710_1_7296 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2133 (ec60404_4710_1_6508 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2133 (ec60404_4710_1_5363 j m) (ec60404_4710_1_6508 j D R z m tiny) (ec60404_4710_1_7234 j D R z m tiny)

private theorem ec60404_4710_1_7345 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5290 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_2077) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2077 (ec60404_4710_1_5290 m) (ec60404_4710_1_6503 j D R z m tiny) (ec60404_4710_1_7296 j D R z m tiny)

private theorem ec60404_4710_1_7346 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2077 (ec60404_4710_1_6503 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2077 (ec60404_4710_1_5290 m) (ec60404_4710_1_6503 j D R z m tiny) (ec60404_4710_1_7296 j D R z m tiny)

private theorem ec60404_4710_1_7347 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5290 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_2077) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2077 (ec60404_4710_1_5290 m) (ec60404_4710_1_6503 j D R z m tiny) (ec60404_4710_1_7296 j D R z m tiny)

private theorem ec60404_4710_1_7396 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5328 m) ec60404_4710_1_3527 → @Eq Real (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3435 ec60404_4710_1_3527) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) ec60404_4710_1_3435 ec60404_4710_1_3527 (ec60404_4710_1_7345 j D R z m tiny)

private theorem ec60404_4710_1_7413 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_2018 (ec60404_4710_1_6500 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_2018 (ec60404_4710_1_4896 z) (ec60404_4710_1_6500 j D R z m tiny) (ec60404_4710_1_7346 j D R z m tiny)

private theorem ec60404_4710_1_7415 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_2018) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2018 (ec60404_4710_1_4896 z) (ec60404_4710_1_6500 j D R z m tiny) (ec60404_4710_1_7346 j D R z m tiny)

private theorem ec60404_4710_1_7442 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z))) (Nat.mul (nat_lit 1048576) ec60404_4710_1_3423) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_4896 z) ec60404_4710_1_3423 (nat_lit 1048576) (ec60404_4710_1_7415 j D R z m tiny)

private theorem ec60404_4710_1_7464 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5737 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1982) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1982 (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_6487 j D R z m tiny) (ec60404_4710_1_7413 j D R z m tiny)

private theorem ec60404_4710_1_7465 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5737 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1982) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1982 (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_6487 j D R z m tiny) (ec60404_4710_1_7413 j D R z m tiny)

private theorem ec60404_4710_1_7466 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1982 (ec60404_4710_1_6487 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1982 (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_6487 j D R z m tiny) (ec60404_4710_1_7413 j D R z m tiny)

private theorem ec60404_4710_1_7468 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m)) (Nat.add ec60404_4710_1_3595 ec60404_4710_1_3604) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_3595 ec60404_4710_1_3604 (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2360 (ec60404_4710_1_940 j) (ec60404_4710_1_6564 j D R z m tiny) (ec60404_4710_1_7012 j D R z m tiny)) (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2412 (ec60404_4710_1_5347 m) (ec60404_4710_1_6567 j D R z m tiny) (ec60404_4710_1_6996 j D R z m tiny))

private theorem ec60404_4710_1_7475 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_3100 → @LE.le Real Real.instLE (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3441 ec60404_4710_1_3100) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6646 j D R z m tiny (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_3441 ec60404_4710_1_3100 (ec60404_4710_1_7442 j D R z m tiny)

private theorem ec60404_4710_1_7499 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5768 j D R m) ec60404_4710_1_4257 → @Eq Real (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_5768 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3389 ec60404_4710_1_4257) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_5768 j D R m) ec60404_4710_1_3389 ec60404_4710_1_4257 (ec60404_4710_1_7464 j D R z m tiny)

private theorem ec60404_4710_1_7512 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1944 (ec60404_4710_1_6482 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1944 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6482 j D R z m tiny) (ec60404_4710_1_7466 j D R z m tiny)

private theorem ec60404_4710_1_7513 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5426 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1944) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1944 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6482 j D R z m tiny) (ec60404_4710_1_7466 j D R z m tiny)

private theorem ec60404_4710_1_7514 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5426 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1944) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1944 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6482 j D R z m tiny) (ec60404_4710_1_7466 j D R z m tiny)

private theorem ec60404_4710_1_7537 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5284 m) (ec60404_4710_1_5283 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3559 ec60404_4710_1_4353) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5284 m) (ec60404_4710_1_5283 m) ec60404_4710_1_3559 ec60404_4710_1_4353 (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2279 (ec60404_4710_1_5284 m) (ec60404_4710_1_6536 j D R z m tiny) (ec60404_4710_1_7043 j D R z m tiny)) (ec60404_4710_1_6649 j D R z m tiny ec60404_4710_1_382 ec60404_4710_1_3641 ec60404_4710_1_3679 (ec60404_4710_1_6921 j D R z m tiny) (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2607 ec60404_4710_1_382 (ec60404_4710_1_6629 j D R z m tiny) (ec60404_4710_1_6633 j D R z m tiny)))

private theorem ec60404_4710_1_7539 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3559 ec60404_4710_1_4353) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7537 j D R z m tiny (ec60404_4710_1_5236 m)

private theorem ec60404_4710_1_7552 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5416 j m) ec60404_4710_1_3571 → @Eq Real (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3377 ec60404_4710_1_3571) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_3377 ec60404_4710_1_3571 (ec60404_4710_1_7513 j D R z m tiny)

private theorem ec60404_4710_1_7553 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5737 j D R m) ec60404_4710_1_3397 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5737 j D R m)) (Nat.add ec60404_4710_1_3374 ec60404_4710_1_3397) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5426 j m) (ec60404_4710_1_5737 j D R m) ec60404_4710_1_3374 ec60404_4710_1_3397 (ec60404_4710_1_7514 j D R z m tiny)

private theorem ec60404_4710_1_7569 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 399)) ec60404_4710_1_4528) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4528 Bool.false (nat_lit 399) (ec60404_4710_1_7539 j D R z m tiny)

private theorem ec60404_4710_1_7571 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1887) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1887 (ec60404_4710_1_5360 m) (ec60404_4710_1_6477 j D R z m tiny) (ec60404_4710_1_7512 j D R z m tiny)

private theorem ec60404_4710_1_7572 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1887 (ec60404_4710_1_6477 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1887 (ec60404_4710_1_5360 m) (ec60404_4710_1_6477 j D R z m tiny) (ec60404_4710_1_7512 j D R z m tiny)

private theorem ec60404_4710_1_7591 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_5478 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3502 ec60404_4710_1_3634) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7204 j D R z m tiny (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2504 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6595 j D R z m tiny) (ec60404_4710_1_6922 j D R z m tiny))

private theorem ec60404_4710_1_7592 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3502 ec60404_4710_1_3634) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7591 j D R z m tiny (ec60404_4710_1_5465 j D R m)

private theorem ec60404_4710_1_7602 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4529 ec60404_4710_1_4554) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4529 ec60404_4710_1_4554 Bool.false Bool.false (ec60404_4710_1_7569 j D R z m tiny)

private theorem ec60404_4710_1_7606 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_4710_1_5360 m))) (Nat.mul (nat_lit 4) ec60404_4710_1_3349) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_5360 m) ec60404_4710_1_3349 (nat_lit 4) (ec60404_4710_1_7571 j D R z m tiny)

private theorem ec60404_4710_1_7607 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5461 m) ec60404_4710_1_3342 → @Eq Real (ec60404_4710_1_5461 m) (ec60404_4710_1_5360 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3349 ec60404_4710_1_3342) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny (ec60404_4710_1_5360 m) (ec60404_4710_1_5461 m) ec60404_4710_1_3349 ec60404_4710_1_3342 (ec60404_4710_1_7571 j D R z m tiny)

private theorem ec60404_4710_1_7620 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4295) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4295 Bool.false (nat_lit 26214399) (ec60404_4710_1_7592 j D R z m tiny)

private theorem ec60404_4710_1_7622 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1811 (ec60404_4710_1_6459 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1811 (ec60404_4710_1_5461 m) (ec60404_4710_1_6459 j D R z m tiny) (ec60404_4710_1_7572 j D R z m tiny)

private theorem ec60404_4710_1_7623 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5461 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1811) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1811 (ec60404_4710_1_5461 m) (ec60404_4710_1_6459 j D R z m tiny) (ec60404_4710_1_7572 j D R z m tiny)

private theorem ec60404_4710_1_7624 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5461 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1811) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1811 (ec60404_4710_1_5461 m) (ec60404_4710_1_6459 j D R z m tiny) (ec60404_4710_1_7572 j D R z m tiny)

private theorem ec60404_4710_1_7640 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5290 m) ec60404_4710_1_3440 → @Eq Real (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3382 ec60404_4710_1_3440) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) ec60404_4710_1_3382 ec60404_4710_1_3440 (ec60404_4710_1_7606 j D R z m tiny)

private theorem ec60404_4710_1_7654 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_135) ec60404_4710_1_2824 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5461 m) ec60404_4710_1_135)) (Nat.add ec60404_4710_1_3334 ec60404_4710_1_2824) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6640 j D R z m tiny (ec60404_4710_1_5461 m) ec60404_4710_1_135 ec60404_4710_1_3334 ec60404_4710_1_2824 (ec60404_4710_1_7624 j D R z m tiny)

private theorem ec60404_4710_1_7667 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5364 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1744) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1744 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6425 j D R z m tiny) (ec60404_4710_1_7622 j D R z m tiny)

private theorem ec60404_4710_1_7668 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5364 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1744) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1744 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6425 j D R z m tiny) (ec60404_4710_1_7622 j D R z m tiny)

private theorem ec60404_4710_1_7669 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1744 (ec60404_4710_1_6425 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1744 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6425 j D R z m tiny) (ec60404_4710_1_7622 j D R z m tiny)

private theorem ec60404_4710_1_7690 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5604 j m) (ec60404_4710_1_5616 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3487 ec60404_4710_1_3617) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7280 j D R z m tiny (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2449 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6572 j D R z m tiny) (ec60404_4710_1_6974 j D R z m tiny))

private theorem ec60404_4710_1_7691 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3487 ec60404_4710_1_3617) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7690 j D R z m tiny (ec60404_4710_1_5611 j m)

private theorem ec60404_4710_1_7701 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1718 (ec60404_4710_1_6406 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1718 (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_6406 j D R z m tiny) (ec60404_4710_1_7669 j D R z m tiny)

private theorem ec60404_4710_1_7702 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5808 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1718) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1718 (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_6406 j D R z m tiny) (ec60404_4710_1_7669 j D R z m tiny)

private theorem ec60404_4710_1_7703 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5808 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1718) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1718 (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_6406 j D R z m tiny) (ec60404_4710_1_7669 j D R z m tiny)

private theorem ec60404_4710_1_7721 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4285) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4285 Bool.false (nat_lit 26214399) (ec60404_4710_1_7691 j D R z m tiny)

private theorem ec60404_4710_1_7740 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5822 j D R m) ec60404_4710_1_4182 → @Eq Real (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_5822 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3306 ec60404_4710_1_4182) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_5822 j D R m) ec60404_4710_1_3306 ec60404_4710_1_4182 (ec60404_4710_1_7703 j D R z m tiny)

private theorem ec60404_4710_1_7747 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1661 (ec60404_4710_1_6390 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1661 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6390 j D R z m tiny) (ec60404_4710_1_7701 j D R z m tiny)

private theorem ec60404_4710_1_7748 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5172 tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1661) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1661 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6390 j D R z m tiny) (ec60404_4710_1_7701 j D R z m tiny)

private theorem ec60404_4710_1_7749 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5172 tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1661) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1661 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6390 j D R z m tiny) (ec60404_4710_1_7701 j D R z m tiny)

private theorem ec60404_4710_1_7754 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4292 ec60404_4710_1_4306) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4292 ec60404_4710_1_4306 Bool.false Bool.false (ec60404_4710_1_7721 j D R z m tiny)

private theorem ec60404_4710_1_7779 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5525 z m) ec60404_4710_1_3199 → @LE.le Real Real.instLE (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5525 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3278 ec60404_4710_1_3199) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6646 j D R z m tiny (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5525 z m) ec60404_4710_1_3278 ec60404_4710_1_3199 (ec60404_4710_1_7749 j D R z m tiny)

private theorem ec60404_4710_1_7780 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5808 j D R m) ec60404_4710_1_3300 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5808 j D R m)) (Nat.add ec60404_4710_1_3281 ec60404_4710_1_3300) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5808 j D R m) ec60404_4710_1_3281 ec60404_4710_1_3300 (ec60404_4710_1_7748 j D R z m tiny)

private theorem ec60404_4710_1_7792 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5821 j D R m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1587) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1587 (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_6239 j D R z m) (ec60404_4710_1_7747 j D R z m tiny)

private theorem ec60404_4710_1_7793 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1587 (ec60404_4710_1_6239 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1587 (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_6239 j D R z m) (ec60404_4710_1_7747 j D R z m tiny)

private theorem ec60404_4710_1_7794 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5821 j D R m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1587) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1587 (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_6239 j D R z m) (ec60404_4710_1_7747 j D R z m tiny)

private theorem ec60404_4710_1_7830 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5833 j D R m tiny) ec60404_4710_1_4099 → @Eq Real (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_5833 j D R m tiny) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3257 ec60404_4710_1_4099) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_5833 j D R m tiny) ec60404_4710_1_3257 ec60404_4710_1_4099 (ec60404_4710_1_7792 j D R z m tiny)

private theorem ec60404_4710_1_7836 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5444 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1520) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1520 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6221 j D R z m) (ec60404_4710_1_7793 j D R z m tiny)

private theorem ec60404_4710_1_7837 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5444 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1520) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1520 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6221 j D R z m) (ec60404_4710_1_7793 j D R z m tiny)

private theorem ec60404_4710_1_7838 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1520 (ec60404_4710_1_6221 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1520 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6221 j D R z m) (ec60404_4710_1_7793 j D R z m tiny)

private theorem ec60404_4710_1_7867 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5381 z m) ec60404_4710_1_3324 → @Eq Real (ec60404_4710_1_5444 z m) (ec60404_4710_1_5381 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3244 ec60404_4710_1_3324) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5444 z m) (ec60404_4710_1_5381 z m) ec60404_4710_1_3244 ec60404_4710_1_3324 (ec60404_4710_1_7836 j D R z m tiny)

private theorem ec60404_4710_1_7868 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5616 j m))) (Nat.mul (nat_lit 256) ec60404_4710_1_3610) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (Nat.add ec60404_4710_1_4840 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3610) ec60404_4710_1_3244)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_4840 s → @LE.le Real Real.instLE (ec60404_4710_1_5469 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5616 j m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_4840 (ec60404_4710_1_5469 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5616 j m)) ec60404_4710_1_3244 (Nat.mul (nat_lit 256) ec60404_4710_1_3610) (ec60404_4710_1_7836 j D R z m tiny)

private theorem ec60404_4710_1_7878 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5525 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1479) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1479 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6155 j D R z m) (ec60404_4710_1_7838 j D R z m tiny)

private theorem ec60404_4710_1_7879 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1479 (ec60404_4710_1_6155 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1479 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6155 j D R z m) (ec60404_4710_1_7838 j D R z m tiny)

private theorem ec60404_4710_1_7880 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5525 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1479) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1479 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6155 j D R z m) (ec60404_4710_1_7838 j D R z m tiny)

private theorem ec60404_4710_1_7910 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5444 z m) ec60404_4710_1_3239 → @Eq Real (ec60404_4710_1_5525 z m) (ec60404_4710_1_5444 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3210 ec60404_4710_1_3239) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5525 z m) (ec60404_4710_1_5444 z m) ec60404_4710_1_3210 ec60404_4710_1_3239 (ec60404_4710_1_7878 j D R z m tiny)

private theorem ec60404_4710_1_7926 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5382 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1442) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1442 (ec60404_4710_1_5382 m) (ec60404_4710_1_6121 j D R z m) (ec60404_4710_1_7879 j D R z m tiny)

private theorem ec60404_4710_1_7927 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5382 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1442) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1442 (ec60404_4710_1_5382 m) (ec60404_4710_1_6121 j D R z m) (ec60404_4710_1_7879 j D R z m tiny)

private theorem ec60404_4710_1_7928 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1442 (ec60404_4710_1_6121 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1442 (ec60404_4710_1_5382 m) (ec60404_4710_1_6121 j D R z m) (ec60404_4710_1_7879 j D R z m tiny)

private theorem ec60404_4710_1_7953 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5382 m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3182) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_5382 m) ec60404_4710_1_3182 (nat_lit 65536) (ec60404_4710_1_7927 j D R z m tiny)

private theorem ec60404_4710_1_7963 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5321 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1360) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1360 (ec60404_4710_1_5321 m) (ec60404_4710_1_6074 j D R z m) (ec60404_4710_1_7928 j D R z m tiny)

private theorem ec60404_4710_1_7964 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1360) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1360 (ec60404_4710_1_5321 m) (ec60404_4710_1_6074 j D R z m) (ec60404_4710_1_7928 j D R z m tiny)

private theorem ec60404_4710_1_7965 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1360 (ec60404_4710_1_6074 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1360 (ec60404_4710_1_5321 m) (ec60404_4710_1_6074 j D R z m) (ec60404_4710_1_7928 j D R z m tiny)

private theorem ec60404_4710_1_7989 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5380 m) ec60404_4710_1_3907 → @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3198 ec60404_4710_1_3907) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_3198 ec60404_4710_1_3907 (ec60404_4710_1_7953 j D R z m tiny)

private theorem ec60404_4710_1_7990 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5321 m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3145) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_5321 m) ec60404_4710_1_3145 (nat_lit 65536) (ec60404_4710_1_7963 j D R z m tiny)

private theorem ec60404_4710_1_7991 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_379 ec60404_4710_1_2700 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3146 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_3146 ec60404_4710_1_2700 (ec60404_4710_1_7964 j D R z m tiny)

private theorem ec60404_4710_1_7996 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1347 (ec60404_4710_1_6052 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1347 (ec60404_4710_1_5231 m) (ec60404_4710_1_6052 j D R z m) (ec60404_4710_1_7965 j D R z m tiny)

private theorem ec60404_4710_1_7997 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5231 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1347) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1347 (ec60404_4710_1_5231 m) (ec60404_4710_1_6052 j D R z m) (ec60404_4710_1_7965 j D R z m tiny)

private theorem ec60404_4710_1_7998 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1347) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1347 (ec60404_4710_1_5231 m) (ec60404_4710_1_6052 j D R z m) (ec60404_4710_1_7965 j D R z m tiny)

private theorem ec60404_4710_1_8030 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5305 m) ec60404_4710_1_3900 → @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3176 ec60404_4710_1_3900) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_3176 ec60404_4710_1_3900 (ec60404_4710_1_7990 j D R z m tiny)

private theorem ec60404_4710_1_8033 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1080) ec60404_4710_1_2917 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_1080)) (Nat.add ec60404_4710_1_3137 ec60404_4710_1_2917) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6640 j D R z m tiny (ec60404_4710_1_5231 m) ec60404_4710_1_1080 ec60404_4710_1_3137 ec60404_4710_1_2917 (ec60404_4710_1_7997 j D R z m tiny)

private theorem ec60404_4710_1_8034 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_379 ec60404_4710_1_2700 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3124 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_3124 ec60404_4710_1_2700 (ec60404_4710_1_7998 j D R z m tiny)

private theorem ec60404_4710_1_8044 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1262 (ec60404_4710_1_6029 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1262 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6029 j D R z m) (ec60404_4710_1_7996 j D R z m tiny)

private theorem ec60404_4710_1_8045 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5292 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1262) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1262 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6029 j D R z m) (ec60404_4710_1_7996 j D R z m tiny)

private theorem ec60404_4710_1_8046 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5292 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1262) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1262 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6029 j D R z m) (ec60404_4710_1_7996 j D R z m tiny)

private theorem ec60404_4710_1_8054 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5604 j m) (ec60404_4710_1_5479 j D R m)) (Nat.add ec60404_4710_1_3473 ec60404_4710_1_3504) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7277 j D R z m tiny (ec60404_4710_1_7146 j D R z m tiny)

private theorem ec60404_4710_1_8069 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LE.le Real Real.instLE (ec60404_4710_1_5502 m) (ec60404_4710_1_5821 j D R m tiny) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3654 ec60404_4710_1_3266) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6646 j D R z m tiny (ec60404_4710_1_5502 m) (ec60404_4710_1_5821 j D R m tiny) ec60404_4710_1_3654 ec60404_4710_1_3266 (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2553 (ec60404_4710_1_5502 m) (ec60404_4710_1_6600 j D R z m tiny) (ec60404_4710_1_6815 j D R z m tiny)) (ec60404_4710_1_7794 j D R z m tiny)

private theorem ec60404_4710_1_8084 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5382 m) ec60404_4710_1_3170 → @LT.lt Real Real.instLT (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3107 ec60404_4710_1_3170) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_3107 ec60404_4710_1_3170 (ec60404_4710_1_8046 j D R z m tiny)

private theorem ec60404_4710_1_8088 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1211) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1211 (ec60404_4710_1_4948 z) (ec60404_4710_1_6017 j D R z m) (ec60404_4710_1_8044 j D R z m tiny)

private theorem ec60404_4710_1_8090 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1211 (ec60404_4710_1_6017 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1211 (ec60404_4710_1_4948 z) (ec60404_4710_1_6017 j D R z m) (ec60404_4710_1_8044 j D R z m tiny)

private theorem ec60404_4710_1_8109 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3576 ec60404_4710_1_4309) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) ec60404_4710_1_3576 ec60404_4710_1_4309 (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2325 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6540 j D R z m tiny) (ec60404_4710_1_7026 j D R z m tiny)) (ec60404_4710_1_7468 j D R z m tiny)

private theorem ec60404_4710_1_8121 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3435 ec60404_4710_1_3527) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7396 j D R z m tiny (ec60404_4710_1_7063 j D R z m tiny)

private theorem ec60404_4710_1_8122 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3435 ec60404_4710_1_3527) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8121 j D R z m tiny (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_8130 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4948 z))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3071) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_4948 z) ec60404_4710_1_3071 (nat_lit 65536) (ec60404_4710_1_8088 j D R z m tiny)

private theorem ec60404_4710_1_8134 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1171 (ec60404_4710_1_5983 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1171 (ec60404_4710_1_4928 z) (ec60404_4710_1_5983 j D R z m) (ec60404_4710_1_8090 j D R z m tiny)

private theorem ec60404_4710_1_8135 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1171) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1171 (ec60404_4710_1_4928 z) (ec60404_4710_1_5983 j D R z m) (ec60404_4710_1_8090 j D R z m tiny)

private theorem ec60404_4710_1_8136 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1171) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1171 (ec60404_4710_1_4928 z) (ec60404_4710_1_5983 j D R z m) (ec60404_4710_1_8090 j D R z m tiny)

private theorem ec60404_4710_1_8160 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 6683852799)) ec60404_4710_1_4252) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4252 Bool.false (nat_lit 6683852799) (ec60404_4710_1_8122 j D R z m tiny)

private theorem ec60404_4710_1_8162 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3576 ec60404_4710_1_4309) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8109 j D R z m tiny (ec60404_4710_1_6691 j hj m)

private theorem ec60404_4710_1_8163 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3377 ec60404_4710_1_3571) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7552 j D R z m tiny (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2325 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6540 j D R z m tiny) (ec60404_4710_1_7026 j D R z m tiny))

private theorem ec60404_4710_1_8164 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3377 ec60404_4710_1_3571) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8163 j D R z m tiny (ec60404_4710_1_5696 j m)

private theorem ec60404_4710_1_8166 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_4954 z) ec60404_4710_1_3874 → @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3088 ec60404_4710_1_3874) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_3088 ec60404_4710_1_3874 (ec60404_4710_1_8130 j D R z m tiny)

private theorem ec60404_4710_1_8171 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4928 z))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3047) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_4928 z) ec60404_4710_1_3047 (nat_lit 65536) (ec60404_4710_1_8136 j D R z m tiny)

private theorem ec60404_4710_1_8172 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_379 ec60404_4710_1_2700 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3050 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_3050 ec60404_4710_1_2700 (ec60404_4710_1_8135 j D R z m tiny)

private theorem ec60404_4710_1_8181 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1120 (ec60404_4710_1_5965 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1120 (ec60404_4710_1_111 z) (ec60404_4710_1_5965 j D R z m) (ec60404_4710_1_8134 j D R z m tiny)

private theorem ec60404_4710_1_8182 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1120) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1120 (ec60404_4710_1_111 z) (ec60404_4710_1_5965 j D R z m) (ec60404_4710_1_8134 j D R z m tiny)

private theorem ec60404_4710_1_8195 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4516) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4516 Bool.false (nat_lit 26214399) (ec60404_4710_1_8162 j D hj R z m tiny)

private theorem ec60404_4710_1_8198 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4243) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4243 Bool.false (nat_lit 26214399) (ec60404_4710_1_8164 j D R z m tiny)

private theorem ec60404_4710_1_8211 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_4924 z) ec60404_4710_1_3870 → @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3079 ec60404_4710_1_3870) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_3079 ec60404_4710_1_3870 (ec60404_4710_1_8171 j D R z m tiny)

private theorem ec60404_4710_1_8214 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_379 ec60404_4710_1_2700 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2992 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_2992 ec60404_4710_1_2700 (ec60404_4710_1_8182 j D R z m tiny)

private theorem ec60404_4710_1_8216 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1048 (ec60404_4710_1_5933 z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1048 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5933 z m) (ec60404_4710_1_8181 j D R z m tiny)

private theorem ec60404_4710_1_8217 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5237 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_1048) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_1048 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5933 z m) (ec60404_4710_1_8181 j D R z m tiny)

private theorem ec60404_4710_1_8218 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5237 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1048) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1048 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5933 z m) (ec60404_4710_1_8181 j D R z m tiny)

private theorem ec60404_4710_1_8233 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4255 ec60404_4710_1_4260) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4255 ec60404_4710_1_4260 Bool.false Bool.false (ec60404_4710_1_8198 j D R z m tiny)

private theorem ec60404_4710_1_8253 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_111 z) ec60404_4710_1_2992 → @LT.lt Real Real.instLT (ec60404_4710_1_5237 j D R) (ec60404_4710_1_111 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2977 ec60404_4710_1_2992) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_5237 j D R) (ec60404_4710_1_111 z) ec60404_4710_1_2977 ec60404_4710_1_2992 (ec60404_4710_1_8218 j D R z m tiny)

private theorem ec60404_4710_1_8257 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5387 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_1023) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_1023 (ec60404_4710_1_5387 z m) (ec60404_4710_1_5858 m) (ec60404_4710_1_8216 j D R z m tiny)

private theorem ec60404_4710_1_8259 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_1023 (ec60404_4710_1_5858 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_1023 (ec60404_4710_1_5387 z m) (ec60404_4710_1_5858 m) (ec60404_4710_1_8216 j D R z m tiny)

private theorem ec60404_4710_1_8276 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5364 z m) ec60404_4710_1_3321 → @Eq Real (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2954 ec60404_4710_1_3321) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny (ec60404_4710_1_5387 z m) (ec60404_4710_1_5364 z m) ec60404_4710_1_2954 ec60404_4710_1_3321 (ec60404_4710_1_8257 j D R z m tiny)

private theorem ec60404_4710_1_8277 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_972 (ec60404_4710_1_5826 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_972 ec60404_4710_1_1080 (ec60404_4710_1_5826 m) (ec60404_4710_1_8259 j D R z m tiny)

private theorem ec60404_4710_1_8278 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_1080 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_972) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_972 ec60404_4710_1_1080 (ec60404_4710_1_5826 m) (ec60404_4710_1_8259 j D R z m tiny)

private theorem ec60404_4710_1_8279 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_972) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_972 ec60404_4710_1_1080 (ec60404_4710_1_5826 m) (ec60404_4710_1_8259 j D R z m tiny)

private theorem ec60404_4710_1_8291 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_1086 ec60404_4710_1_2764 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_1080 ec60404_4710_1_1086) (Nat.add ec60404_4710_1_2928 ec60404_4710_1_2764) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny ec60404_4710_1_1080 ec60404_4710_1_1086 ec60404_4710_1_2928 ec60404_4710_1_2764 (ec60404_4710_1_8278 j D R z m tiny)

private theorem ec60404_4710_1_8292 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_906 (ec60404_4710_1_5769 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_906 (ec60404_4710_1_5332 m) (ec60404_4710_1_5769 m) (ec60404_4710_1_8277 j D R z m tiny)

private theorem ec60404_4710_1_8293 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5332 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_906) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_906 (ec60404_4710_1_5332 m) (ec60404_4710_1_5769 m) (ec60404_4710_1_8277 j D R z m tiny)

private theorem ec60404_4710_1_8294 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5332 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_906) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_906 (ec60404_4710_1_5332 m) (ec60404_4710_1_5769 m) (ec60404_4710_1_8277 j D R z m tiny)

private theorem ec60404_4710_1_8310 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (Nat.add ec60404_4710_1_4840 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3610) ec60404_4710_1_3244)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_4840 s → @LE.le Real Real.instLE (ec60404_4710_1_5469 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5616 j m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7868 j D R z m tiny (ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_5616 j m) ec60404_4710_1_3610 (nat_lit 256) (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2449 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6572 j D R z m tiny) (ec60404_4710_1_6974 j D R z m tiny)))

private theorem ec60404_4710_1_8311 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (Nat.add ec60404_4710_1_4840 (Nat.mul (Nat.succ (nat_lit 102399)) (Nat.add (Nat.mul (nat_lit 256) ec60404_4710_1_3610) ec60404_4710_1_3244)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_4840 s → @LE.le Real Real.instLE (ec60404_4710_1_5469 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5616 j m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8310 j D R z m tiny (nat_lit 102399)

private theorem ec60404_4710_1_8312 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_4840 s → @LE.le Real Real.instLE (ec60404_4710_1_5469 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5616 j m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8311 j D R z m tiny (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_8313 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_4840 Bool.true → @LE.le Real Real.instLE (ec60404_4710_1_5469 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_5616 j m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8312 j D R z m tiny Bool.true

private theorem ec60404_4710_1_8316 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5332 m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_2884) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_5332 m) ec60404_4710_1_2884 (nat_lit 65536) (ec60404_4710_1_8293 j D R z m tiny)

private theorem ec60404_4710_1_8318 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_837 (ec60404_4710_1_5684 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_837 (ec60404_4710_1_5224 m) (ec60404_4710_1_5684 m) (ec60404_4710_1_8292 j D R z m tiny)

private theorem ec60404_4710_1_8319 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5224 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_837) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_837 (ec60404_4710_1_5224 m) (ec60404_4710_1_5684 m) (ec60404_4710_1_8292 j D R z m tiny)

private theorem ec60404_4710_1_8320 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5224 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_837) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_837 (ec60404_4710_1_5224 m) (ec60404_4710_1_5684 m) (ec60404_4710_1_8292 j D R z m tiny)

private theorem ec60404_4710_1_8346 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5314 m) ec60404_4710_1_3825 → @LT.lt Real Real.instLT (ec60404_4710_1_5386 m) (ec60404_4710_1_5314 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2910 ec60404_4710_1_3825) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_5386 m) (ec60404_4710_1_5314 m) ec60404_4710_1_2910 ec60404_4710_1_3825 (ec60404_4710_1_8316 j D R z m tiny)

private theorem ec60404_4710_1_8348 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_379 ec60404_4710_1_2700 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5224 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2856 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5224 m) ec60404_4710_1_379 ec60404_4710_1_2856 ec60404_4710_1_2700 (ec60404_4710_1_8319 j D R z m tiny)

private theorem ec60404_4710_1_8349 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5232 m) ec60404_4710_1_2836 → @Eq Real (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2862 ec60404_4710_1_2836) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2862 ec60404_4710_1_2836 (ec60404_4710_1_8320 j D R z m tiny)

private theorem ec60404_4710_1_8350 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_716 (ec60404_4710_1_5565 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_716 (ec60404_4710_1_5232 m) (ec60404_4710_1_5565 m) (ec60404_4710_1_8318 j D R z m tiny)

private theorem ec60404_4710_1_8351 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_5232 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_716 (ec60404_4710_1_5232 m) (ec60404_4710_1_5565 m) (ec60404_4710_1_8318 j D R z m tiny)

private theorem ec60404_4710_1_8352 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5232 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_716 (ec60404_4710_1_5232 m) (ec60404_4710_1_5565 m) (ec60404_4710_1_8318 j D R z m tiny)

private theorem ec60404_4710_1_8367 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_572) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_572 ec60404_4710_1_135 (ec60404_4710_1_5458 m) (ec60404_4710_1_8350 j D R z m tiny)

private theorem ec60404_4710_1_8368 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_572 (ec60404_4710_1_5458 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_572 ec60404_4710_1_135 (ec60404_4710_1_5458 m) (ec60404_4710_1_8350 j D R z m tiny)

private theorem ec60404_4710_1_8369 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_572) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_572 ec60404_4710_1_135 (ec60404_4710_1_5458 m) (ec60404_4710_1_8350 j D R z m tiny)

private theorem ec60404_4710_1_8370 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5257 m) ec60404_4710_1_3670 → @Eq Real (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2835 ec60404_4710_1_3670) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) ec60404_4710_1_2835 ec60404_4710_1_3670 (ec60404_4710_1_8352 j D R z m tiny)

private theorem ec60404_4710_1_8391 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_499) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_499 ec60404_4710_1_130 (ec60404_4710_1_5312 m) (ec60404_4710_1_8368 j D R z m tiny)

private theorem ec60404_4710_1_8392 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_130) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_499) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_499 ec60404_4710_1_130 (ec60404_4710_1_5312 m) (ec60404_4710_1_8368 j D R z m tiny)

private theorem ec60404_4710_1_8393 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_499 (ec60404_4710_1_5312 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_499 ec60404_4710_1_130 (ec60404_4710_1_5312 m) (ec60404_4710_1_8368 j D R z m tiny)

private theorem ec60404_4710_1_8407 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_130)) ec60404_4710_1_2804 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_130 ec60404_4710_1_2804 (ec60404_4710_1_8391 j D R z m tiny)

private theorem ec60404_4710_1_8408 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_995 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_290) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_290 (ec60404_4710_1_995 m) ec60404_4710_1_1851 (ec60404_4710_1_8393 j D R z m tiny)

private theorem ec60404_4710_1_8409 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (ec60404_4710_1_995 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_290) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_290 (ec60404_4710_1_995 m) ec60404_4710_1_1851 (ec60404_4710_1_8393 j D R z m tiny)

private theorem ec60404_4710_1_8410 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_290 ec60404_4710_1_1851 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_290 (ec60404_4710_1_995 m) ec60404_4710_1_1851 (ec60404_4710_1_8393 j D R z m tiny)

private theorem ec60404_4710_1_8411 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_1001 ec60404_4710_1_2722 → @Eq Real ec60404_4710_1_130 ec60404_4710_1_1001 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2803 ec60404_4710_1_2722) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny ec60404_4710_1_130 ec60404_4710_1_1001 ec60404_4710_1_2803 ec60404_4710_1_2722 (ec60404_4710_1_8392 j D R z m tiny)

private theorem ec60404_4710_1_8426 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1001) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_213) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_213 ec60404_4710_1_1001 ec60404_4710_1_1102 (ec60404_4710_1_8410 j D R z m tiny)

private theorem ec60404_4710_1_8427 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_213 ec60404_4710_1_1102 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_213 ec60404_4710_1_1001 ec60404_4710_1_1102 (ec60404_4710_1_8410 j D R z m tiny)

private theorem ec60404_4710_1_8428 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_213) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_213 ec60404_4710_1_1001 ec60404_4710_1_1102 (ec60404_4710_1_8410 j D R z m tiny)

private theorem ec60404_4710_1_8429 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_135 ec60404_4710_1_2820 → @Eq Real ec60404_4710_1_135 ec60404_4710_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2804 ec60404_4710_1_2820) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny ec60404_4710_1_157 ec60404_4710_1_135 ec60404_4710_1_2804 ec60404_4710_1_2820 (ec60404_4710_1_8407 j D R z m tiny)

private theorem ec60404_4710_1_8430 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec60404_4710_1_995 m))) (Nat.mul (nat_lit 8) ec60404_4710_1_2774) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_995 m) ec60404_4710_1_2774 (nat_lit 8) (ec60404_4710_1_8408 j D R z m tiny)

private theorem ec60404_4710_1_8442 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny) ec60404_4710_1_50 ec60404_4710_1_599 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6632 j D R z m tiny ec60404_4710_1_50 ec60404_4710_1_364 ec60404_4710_1_599 (ec60404_4710_1_8427 j D R z m tiny)

private theorem ec60404_4710_1_8443 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2635 ec60404_4710_1_50) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_50 ec60404_4710_1_364 ec60404_4710_1_599 (ec60404_4710_1_8427 j D R z m tiny)

private theorem ec60404_4710_1_8444 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 ec60404_4710_1_50) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_50 ec60404_4710_1_364 ec60404_4710_1_599 (ec60404_4710_1_8427 j D R z m tiny)

private theorem ec60404_4710_1_8445 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_4710_1_1001) (Nat.mul (nat_lit 1) ec60404_4710_1_2722) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6637 j D R z m tiny ec60404_4710_1_1001 ec60404_4710_1_2722 (nat_lit 1) (ec60404_4710_1_8428 j D R z m tiny)

private theorem ec60404_4710_1_8446 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_4710_1_1001)) (Nat.mul (nat_lit 100) ec60404_4710_1_2727) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6639 j D R z m tiny ec60404_4710_1_1001 ec60404_4710_1_2727 (nat_lit 100) (ec60404_4710_1_8426 j D R z m tiny)

private theorem ec60404_4710_1_8447 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5363 j m) ec60404_4710_1_3463 → @LT.lt Real Real.instLT (ec60404_4710_1_5248 m) (ec60404_4710_1_5363 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2798 ec60404_4710_1_3463) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_5248 m) (ec60404_4710_1_5363 j m) ec60404_4710_1_2798 ec60404_4710_1_3463 (ec60404_4710_1_8430 j D R z m tiny)

private theorem ec60404_4710_1_8458 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2835 ec60404_4710_1_3670) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8370 j D R z m tiny (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2581 (ec60404_4710_1_5257 m) (ec60404_4710_1_6627 j D R z m tiny) (ec60404_4710_1_6752 j D R z m tiny))

private theorem ec60404_4710_1_8459 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2835 ec60404_4710_1_3670) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8458 j D R z m tiny (ec60404_4710_1_5409 m)

private theorem ec60404_4710_1_8460 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3382 ec60404_4710_1_3440) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7640 j D R z m tiny (ec60404_4710_1_7347 j D R z m tiny)

private theorem ec60404_4710_1_8462 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) ec60404_4710_1_2635 (ec60404_4710_1_6630 j D R z m tiny)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2635 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6635 j D R z m tiny (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900)) (ec60404_4710_1_8442 j D R z m tiny)

private theorem ec60404_4710_1_8463 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_1725 ec60404_4710_1_3859 → @LT.lt Real Real.instLT ec60404_4710_1_364 ec60404_4710_1_1725 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2689 ec60404_4710_1_3859) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny ec60404_4710_1_364 ec60404_4710_1_1725 ec60404_4710_1_2689 ec60404_4710_1_3859 (ec60404_4710_1_8443 j D R z m tiny)

private theorem ec60404_4710_1_8464 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_395 ec60404_4710_1_2692 → @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2776 ec60404_4710_1_2692) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_2776 ec60404_4710_1_2692 (ec60404_4710_1_8446 j D R z m tiny)

private theorem ec60404_4710_1_8466 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3382 ec60404_4710_1_3440) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8460 j D R z m tiny (ec60404_4710_1_5743 m)

private theorem ec60404_4710_1_8476 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5737 j D R m)) (Nat.add ec60404_4710_1_3374 ec60404_4710_1_3397) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7553 j D R z m tiny (ec60404_4710_1_7465 j D R z m tiny)

private theorem ec60404_4710_1_8479 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 3591884585592422399)) ec60404_4710_1_4131) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4131 Bool.false (nat_lit 3591884585592422399) (ec60404_4710_1_8459 j D R z m tiny)

private theorem ec60404_4710_1_8481 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2679) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_2679 (ec60404_4710_1_6643 j D R z m tiny) (ec60404_4710_1_8444 j D R z m tiny)

private theorem ec60404_4710_1_8482 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2656) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6648 j D R z m tiny (nat_lit 1048576) (ec60404_4710_1_8462 j D R z m tiny)

private theorem ec60404_4710_1_8484 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2679) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8481 j D R z m tiny (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_8485 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_4710_1_232) (Nat.mul (nat_lit 70) ec60404_4710_1_2656) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6648 j D R z m tiny (nat_lit 70) (ec60404_4710_1_8462 j D R z m tiny)

private theorem ec60404_4710_1_8486 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 6683852799)) ec60404_4710_1_4195) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4195 Bool.false (nat_lit 6683852799) (ec60404_4710_1_8466 j D R z m tiny)

private theorem ec60404_4710_1_8497 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2656) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_2656 (ec60404_4710_1_6643 j D R z m tiny) (ec60404_4710_1_8462 j D R z m tiny)

private theorem ec60404_4710_1_8498 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add (nat_lit 0) ec60404_4710_1_2656) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8497 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec60404_4710_1_8499 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 235397748201384994406399)) ec60404_4710_1_2746) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_2746 Bool.false (nat_lit 235397748201384994406399) (ec60404_4710_1_8484 j D R z m tiny)

private theorem ec60404_4710_1_8501 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4213 ec60404_4710_1_4587) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4213 ec60404_4710_1_4587 Bool.false Bool.false (ec60404_4710_1_8486 j D R z m tiny)

private theorem ec60404_4710_1_8512 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 21502137151270736032012330654810629958500116009720482984450690517565039)) ec60404_4710_1_2690) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_2690 Bool.true (nat_lit 21502137151270736032012330654810629958500116009720482984450690517565039) (ec60404_4710_1_8498 j D R z m tiny)

private theorem ec60404_4710_1_8513 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4477 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2779 ec60404_4710_1_4477) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_2779 ec60404_4710_1_4477 Bool.false Bool.true (ec60404_4710_1_8499 j D R z m tiny)

private theorem ec60404_4710_1_8519 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real ec60404_4710_1_382 ec60404_4710_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3692 ec60404_4710_1_2656) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_3692 ec60404_4710_1_2656 (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2607 ec60404_4710_1_382 (ec60404_4710_1_6629 j D R z m tiny) (ec60404_4710_1_6633 j D R z m tiny)) (ec60404_4710_1_8462 j D R z m tiny)

private theorem ec60404_4710_1_8520 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3692 ec60404_4710_1_2656) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8519 j D R z m tiny ec60404_4710_1_1105

private theorem ec60404_4710_1_8534 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 399)) ec60404_4710_1_4093) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4093 Bool.false (nat_lit 399) (ec60404_4710_1_8520 j D R z m tiny)

private theorem ec60404_4710_1_8544 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4109 ec60404_4710_1_4428) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4109 ec60404_4710_1_4428 Bool.false Bool.false (ec60404_4710_1_8534 j D R z m tiny)

private theorem ec60404_4710_1_8553 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5461 m) (ec60404_4710_1_5360 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3349 ec60404_4710_1_3342) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7607 j D R z m tiny (ec60404_4710_1_7623 j D R z m tiny)

private theorem ec60404_4710_1_8554 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3642 ec60404_4710_1_2773) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6645 j D R z m tiny (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) ec60404_4710_1_3642 ec60404_4710_1_2773 (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2523 (ec60404_4710_1_5213 m) (ec60404_4710_1_6599 j D R z m tiny) (ec60404_4710_1_6872 j D R z m tiny)) (ec60404_4710_1_8409 j D R z m tiny)

private theorem ec60404_4710_1_8555 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3642 ec60404_4710_1_2773) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8554 j D R z m tiny (ec60404_4710_1_238 m)

private theorem ec60404_4710_1_8556 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3349 ec60404_4710_1_3342) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8553 j D R z m tiny (ec60404_4710_1_5408 m)

private theorem ec60404_4710_1_8557 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LE.le Real Real.instLE (ec60404_4710_1_1000 j) (ec60404_4710_1_5237 j D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3603 ec60404_4710_1_2975) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6646 j D R z m tiny (ec60404_4710_1_1000 j) (ec60404_4710_1_5237 j D R) ec60404_4710_1_3603 ec60404_4710_1_2975 (ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_940 j) ec60404_4710_1_3587 (nat_lit 1048576) (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2360 (ec60404_4710_1_940 j) (ec60404_4710_1_6564 j D R z m tiny) (ec60404_4710_1_7012 j D R z m tiny))) (ec60404_4710_1_8217 j D R z m tiny)

private theorem ec60404_4710_1_8558 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3603 ec60404_4710_1_2975) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8557 j D R z m tiny (ec60404_4710_1_5226 j D R)

private theorem ec60404_4710_1_8568 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 54807809228799)) ec60404_4710_1_4092) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4092 Bool.false (nat_lit 54807809228799) (ec60404_4710_1_8555 j D R z m tiny)

private theorem ec60404_4710_1_8569 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4149) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4149 Bool.false (nat_lit 26214399) (ec60404_4710_1_8556 j D R z m tiny)

private theorem ec60404_4710_1_8570 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_4133) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4133 Bool.false (nat_lit 24) (ec60404_4710_1_8558 j D R z m tiny)

private theorem ec60404_4710_1_8579 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4111 ec60404_4710_1_4145) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4111 ec60404_4710_1_4145 Bool.false Bool.false (ec60404_4710_1_8568 j D R z m tiny)

private theorem ec60404_4710_1_8598 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5213 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3641 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6649 j D R z m tiny ec60404_4710_1_379 ec60404_4710_1_3641 ec60404_4710_1_2700 (ec60404_4710_1_6921 j D R z m tiny) (ec60404_4710_1_8482 j D R z m tiny)

private theorem ec60404_4710_1_8607 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4292 ec60404_4710_1_4306) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7754 j D R z m tiny (ec60404_4710_1_7620 j D R z m tiny)

private theorem ec60404_4710_1_8615 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4705 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4605 ec60404_4710_1_4705) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4605 ec60404_4710_1_4705 Bool.false Bool.false (ec60404_4710_1_8607 j D R z m tiny)

private theorem ec60404_4710_1_8642 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5808 j D R m)) (Nat.add ec60404_4710_1_3281 ec60404_4710_1_3300) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7780 j D R z m tiny (ec60404_4710_1_7702 j D R z m tiny)

private theorem ec60404_4710_1_8647 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LE.le Real Real.instLE (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3441 ec60404_4710_1_3100) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7475 j D R z m tiny (ec60404_4710_1_8045 j D R z m tiny)

private theorem ec60404_4710_1_8648 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3441 ec60404_4710_1_3100) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8647 j D R z m tiny (ec60404_4710_1_5268 j D R z)

private theorem ec60404_4710_1_8656 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5444 z m) (ec60404_4710_1_5381 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3244 ec60404_4710_1_3324) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7867 j D R z m tiny (ec60404_4710_1_7668 j D R z m tiny)

private theorem ec60404_4710_1_8657 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3244 ec60404_4710_1_3324) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8656 j D R z m tiny (ec60404_4710_1_5406 z m)

private theorem ec60404_4710_1_8659 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_5768 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3389 ec60404_4710_1_4257) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7499 j D R z m tiny (ec60404_4710_1_8054 j D R z m tiny)

private theorem ec60404_4710_1_8660 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 1011025630076991372880630933094399)) ec60404_4710_1_4100) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4100 Bool.false (nat_lit 1011025630076991372880630933094399) (ec60404_4710_1_8648 j D R z m tiny)

private theorem ec60404_4710_1_8663 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5343 m) (ec60404_4710_1_5271 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3687 ec60404_4710_1_4075) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (ec60404_4710_1_5343 m) (ec60404_4710_1_5271 m) ec60404_4710_1_3687 ec60404_4710_1_4075 (ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_5257 m) ec60404_4710_1_3673 (nat_lit 65536) (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2581 (ec60404_4710_1_5257 m) (ec60404_4710_1_6627 j D R z m tiny) (ec60404_4710_1_6752 j D R z m tiny))) (ec60404_4710_1_8598 j D R z m tiny)

private theorem ec60404_4710_1_8664 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26111999)) ec60404_4710_1_4097) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4097 Bool.false (nat_lit 26111999) (ec60404_4710_1_8657 j D R z m tiny)

private theorem ec60404_4710_1_8665 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3687 ec60404_4710_1_4075) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8663 j D R z m tiny (ec60404_4710_1_5437 m)

private theorem ec60404_4710_1_8666 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4079 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4118 ec60404_4710_1_4079) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4118 ec60404_4710_1_4079 Bool.false Bool.false (ec60404_4710_1_8660 j D R z m tiny)

private theorem ec60404_4710_1_8674 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4110 ec60404_4710_1_4166) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4110 ec60404_4710_1_4166 Bool.false Bool.false (ec60404_4710_1_8664 j D R z m tiny)

private theorem ec60404_4710_1_8675 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 54807809228399)) ec60404_4710_1_4474) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4474 Bool.true (nat_lit 54807809228399) (ec60404_4710_1_8665 j D R z m tiny)

private theorem ec60404_4710_1_8684 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LE.le Real Real.instLE (ec60404_4710_1_5172 tiny) (ec60404_4710_1_5525 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3278 ec60404_4710_1_3199) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7779 j D R z m tiny (ec60404_4710_1_7880 j D R z m tiny)

private theorem ec60404_4710_1_8685 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3278 ec60404_4710_1_3199) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_8684 j D R z m tiny (ec60404_4710_1_5602 z m tiny ht ht')

private theorem ec60404_4710_1_8692 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5284 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3556 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6641 j D R z m tiny (ec60404_4710_1_5284 m) ec60404_4710_1_379 ec60404_4710_1_3556 ec60404_4710_1_2700 (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2279 (ec60404_4710_1_5284 m) (ec60404_4710_1_6536 j D R z m tiny) (ec60404_4710_1_7043 j D R z m tiny)) (ec60404_4710_1_8482 j D R z m tiny)

private theorem ec60404_4710_1_8694 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4067) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4067 Bool.false (nat_lit 26214399) (ec60404_4710_1_8685 j D R z m tiny ht ht')

private theorem ec60404_4710_1_8707 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5525 z m) (ec60404_4710_1_5444 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3210 ec60404_4710_1_3239) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7910 j D R z m tiny (ec60404_4710_1_7837 j D R z m tiny)

private theorem ec60404_4710_1_8708 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3210 ec60404_4710_1_3239) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8707 j D R z m tiny (ec60404_4710_1_5491 z m)

private theorem ec60404_4710_1_8716 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4052) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4052 Bool.false (nat_lit 26214399) (ec60404_4710_1_8708 j D R z m tiny)

private theorem ec60404_4710_1_8724 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4556 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4065 ec60404_4710_1_4556) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4065 ec60404_4710_1_4556 Bool.false Bool.false (ec60404_4710_1_8716 j D R z m tiny)

private theorem ec60404_4710_1_8727 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5248 m) (ec60404_4710_1_5363 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2798 ec60404_4710_1_3463) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8447 j D R z m tiny (ec60404_4710_1_7294 j D R z m tiny)

private theorem ec60404_4710_1_8760 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5364 z m) (ec60404_4710_1_5387 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2954 ec60404_4710_1_3321) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8276 j D R z m tiny (ec60404_4710_1_7667 j D R z m tiny)

private theorem ec60404_4710_1_8762 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2954 ec60404_4710_1_3321) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8760 j D R z m tiny (ec60404_4710_1_5924 z m)

private theorem ec60404_4710_1_8774 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26111999)) ec60404_4710_1_4018) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4018 Bool.false (nat_lit 26111999) (ec60404_4710_1_8762 j D R z m tiny)

private theorem ec60404_4710_1_8788 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4025 ec60404_4710_1_4513) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4025 ec60404_4710_1_4513 Bool.false Bool.false (ec60404_4710_1_8774 j D R z m tiny)

private theorem ec60404_4710_1_8791 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3107 ec60404_4710_1_3170) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8084 j D R z m tiny (ec60404_4710_1_7926 j D R z m tiny)

private theorem ec60404_4710_1_8795 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3107 ec60404_4710_1_3170) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8791 j D R z m tiny (ec60404_4710_1_6008 j D R z m genericMarker)

private theorem ec60404_4710_1_8803 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 1011025630076991372880630933094399)) ec60404_4710_1_4008) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4008 Bool.true (nat_lit 1011025630076991372880630933094399) (ec60404_4710_1_8795 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_8808 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5461 m) ec60404_4710_1_135)) (Nat.add ec60404_4710_1_3334 ec60404_4710_1_2824) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7654 j D R z m tiny (ec60404_4710_1_8367 j D R z m tiny)

private theorem ec60404_4710_1_8817 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5502 m) ec60404_4710_1_3658 → @Eq Real (ec60404_4710_1_5502 m) (ec60404_4710_1_5508 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3986 ec60404_4710_1_3658) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny (ec60404_4710_1_5508 m) (ec60404_4710_1_5502 m) ec60404_4710_1_3986 ec60404_4710_1_3658 (ec60404_4710_1_8808 j D R z m tiny)

private theorem ec60404_4710_1_8851 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5347 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5284 m) ec60404_4710_1_379) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3618 ec60404_4710_1_4029) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6644 j D R z m tiny (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5347 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5284 m) ec60404_4710_1_379) ec60404_4710_1_3618 ec60404_4710_1_4029 (ec60404_4710_1_6639 j D R z m tiny (ec60404_4710_1_5347 m) ec60404_4710_1_3606 (nat_lit 65536) (ec60404_4710_1_6634 j D R z m tiny ec60404_4710_1_2412 (ec60404_4710_1_5347 m) (ec60404_4710_1_6567 j D R z m tiny) (ec60404_4710_1_6996 j D R z m tiny))) (ec60404_4710_1_8692 j D R z m tiny)

private theorem ec60404_4710_1_8852 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3618 ec60404_4710_1_4029) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8851 j D R z m tiny ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5284 m)).2.1 (ec60404_4710_1_5252 m).1)

private theorem ec60404_4710_1_8861 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 399)) ec60404_4710_1_4446) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4446 Bool.true (nat_lit 399) (ec60404_4710_1_8852 j D R z m tiny)

private theorem ec60404_4710_1_8863 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_1080)) (Nat.add ec60404_4710_1_3137 ec60404_4710_1_2917) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8033 j D R z m tiny (ec60404_4710_1_8279 j D R z m tiny)

private theorem ec60404_4710_1_8865 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5502 m) (ec60404_4710_1_5508 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3986 ec60404_4710_1_3658) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8817 j D R z m tiny (ec60404_4710_1_6635 j D R z m tiny ec60404_4710_1_2553 (ec60404_4710_1_5502 m) (ec60404_4710_1_6600 j D R z m tiny) (ec60404_4710_1_6815 j D R z m tiny))

private theorem ec60404_4710_1_8866 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3986 ec60404_4710_1_3658) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8865 j D R z m tiny (ec60404_4710_1_5905 m)

private theorem ec60404_4710_1_8867 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4478 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4448 ec60404_4710_1_4478) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4448 ec60404_4710_1_4478 Bool.true Bool.true (ec60404_4710_1_8861 j D R z m tiny)

private theorem ec60404_4710_1_8869 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (ec60404_4710_1_5332 m) ec60404_4710_1_2895 → @Eq Real (ec60404_4710_1_5332 m) (ec60404_4710_1_5299 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3955 ec60404_4710_1_2895) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6638 j D R z m tiny (ec60404_4710_1_5299 m) (ec60404_4710_1_5332 m) ec60404_4710_1_3955 ec60404_4710_1_2895 (ec60404_4710_1_8863 j D R z m tiny)

private theorem ec60404_4710_1_8871 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_5822 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3306 ec60404_4710_1_4182) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7740 j D R z m tiny (ec60404_4710_1_8476 j D R z m tiny)

private theorem ec60404_4710_1_8872 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4255 ec60404_4710_1_4260) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8233 j D R z m tiny (ec60404_4710_1_8160 j D R z m tiny)

private theorem ec60404_4710_1_8873 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4435) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4435 Bool.false (nat_lit 26214399) (ec60404_4710_1_8866 j D R z m tiny)

private theorem ec60404_4710_1_8876 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4599 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4440 ec60404_4710_1_4599) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4440 ec60404_4710_1_4599 Bool.false Bool.true (ec60404_4710_1_8873 j D R z m tiny)

private theorem ec60404_4710_1_8877 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5237 j D R) (ec60404_4710_1_111 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2977 ec60404_4710_1_2992) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8253 j D R z m tiny (ec60404_4710_1_8182 j D R z m tiny)

private theorem ec60404_4710_1_8878 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2977 ec60404_4710_1_2992) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_8877 j D R z m tiny (ec60404_4710_1_5298 j D R z genericMarker)

private theorem ec60404_4710_1_8883 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_3947) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_3947 Bool.true (nat_lit 24) (ec60404_4710_1_8878 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_8886 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_2751 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3953 ec60404_4710_1_2751) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_3953 ec60404_4710_1_2751 Bool.true Bool.true (ec60404_4710_1_8883 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_8902 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3146 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7991 j D R z m tiny (ec60404_4710_1_8482 j D R z m tiny)

private theorem ec60404_4710_1_8911 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3124 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8034 j D R z m tiny (ec60404_4710_1_8482 j D R z m tiny)

private theorem ec60404_4710_1_8920 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2862 ec60404_4710_1_2836) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8349 j D R z m tiny (ec60404_4710_1_8351 j D R z m tiny)

private theorem ec60404_4710_1_8921 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2862 ec60404_4710_1_2836) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8920 j D R z m tiny (ec60404_4710_1_5217 m)

private theorem ec60404_4710_1_8923 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3050 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8172 j D R z m tiny (ec60404_4710_1_8482 j D R z m tiny)

private theorem ec60404_4710_1_8925 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 3591884585592422399)) ec60404_4710_1_3864) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_3864 Bool.false (nat_lit 3591884585592422399) (ec60404_4710_1_8921 j D R z m tiny)

private theorem ec60404_4710_1_8928 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2992 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8214 j D R z m tiny (ec60404_4710_1_8482 j D R z m tiny)

private theorem ec60404_4710_1_8930 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_3823 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3876 ec60404_4710_1_3823) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_3876 ec60404_4710_1_3823 Bool.false Bool.false (ec60404_4710_1_8925 j D R z m tiny)

private theorem ec60404_4710_1_8934 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_1080 ec60404_4710_1_1086) (Nat.add ec60404_4710_1_2928 ec60404_4710_1_2764) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8291 j D R z m tiny (ec60404_4710_1_8445 j D R z m tiny)

private theorem ec60404_4710_1_8943 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real ec60404_4710_1_135 ec60404_4710_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2804 ec60404_4710_1_2820) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8429 j D R z m tiny (ec60404_4710_1_8369 j D R z m tiny)

private theorem ec60404_4710_1_8944 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2804 ec60404_4710_1_2820) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8943 j D R z m tiny ec60404_4710_1_83

private theorem ec60404_4710_1_8947 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_5833 j D R m tiny) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3257 ec60404_4710_1_4099) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7830 j D R z m tiny (ec60404_4710_1_8642 j D R z m tiny)

private theorem ec60404_4710_1_8951 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3835) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_3835 Bool.false (nat_lit 26214399) (ec60404_4710_1_8944 j D R z m tiny)

private theorem ec60404_4710_1_8959 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6631 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5224 m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2856 ec60404_4710_1_2700) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8348 j D R z m tiny (ec60404_4710_1_8482 j D R z m tiny)

private theorem ec60404_4710_1_8960 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3842 ec60404_4710_1_4147) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_3842 ec60404_4710_1_4147 Bool.false Bool.false (ec60404_4710_1_8951 j D R z m tiny)

private theorem ec60404_4710_1_8961 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real ec60404_4710_1_130 ec60404_4710_1_1001 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2803 ec60404_4710_1_2722) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8411 j D R z m tiny (ec60404_4710_1_8428 j D R z m tiny)

private theorem ec60404_4710_1_8962 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2803 ec60404_4710_1_2722) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8961 j D R z m tiny (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec60404_4710_1_8970 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_3804) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_3804 Bool.false (nat_lit 26214399) (ec60404_4710_1_8962 j D R z m tiny)

private theorem ec60404_4710_1_8988 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2776 ec60404_4710_1_2692) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8464 j D R z m tiny (ec60404_4710_1_8485 j D R z m tiny)

private theorem ec60404_4710_1_8989 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2776 ec60404_4710_1_2692) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8988 j D R z m tiny OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_8993 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 2353977482013850206207)) ec60404_4710_1_3764) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_3764 Bool.true (nat_lit 2353977482013850206207) (ec60404_4710_1_8989 j D R z m tiny)

private theorem ec60404_4710_1_8996 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4020 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3800 ec60404_4710_1_4020) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_3800 ec60404_4710_1_4020 Bool.true Bool.true (ec60404_4710_1_8993 j D R z m tiny)

private theorem ec60404_4710_1_9022 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4111 ec60404_4710_1_4145) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8579 j D R z m tiny (ec60404_4710_1_8479 j D R z m tiny)

private theorem ec60404_4710_1_9077 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4110 ec60404_4710_1_4166) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8674 j D R z m tiny (ec60404_4710_1_8569 j D R z m tiny)

private theorem ec60404_4710_1_9090 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3198 ec60404_4710_1_3907) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7989 j D R z m tiny (ec60404_4710_1_8902 j D R z m tiny)

private theorem ec60404_4710_1_9091 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3198 ec60404_4710_1_3907) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9090 j D R z m tiny (ec60404_4710_1_6073 j D R z m genericMarker)

private theorem ec60404_4710_1_9093 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 15427026826125966993417830399)) ec60404_4710_1_4346) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4346 Bool.true (nat_lit 15427026826125966993417830399) (ec60404_4710_1_9091 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9094 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5332 m) (ec60404_4710_1_5299 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3955 ec60404_4710_1_2895) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8869 j D R z m tiny (ec60404_4710_1_8294 j D R z m tiny)

private theorem ec60404_4710_1_9096 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3955 ec60404_4710_1_2895) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9094 j D R z m tiny (ec60404_4710_1_5974 j D R z m genericMarker)

private theorem ec60404_4710_1_9098 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4357 ec60404_4710_1_4332) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4357 ec60404_4710_1_4332 Bool.true Bool.false (ec60404_4710_1_9093 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9099 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3176 ec60404_4710_1_3900) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8030 j D R z m tiny (ec60404_4710_1_8911 j D R z m tiny)

private theorem ec60404_4710_1_9100 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 235397748201384994406399)) ec60404_4710_1_4327) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4327 Bool.false (nat_lit 235397748201384994406399) (ec60404_4710_1_9096 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9101 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3176 ec60404_4710_1_3900) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9099 j D R z m tiny (ec60404_4710_1_6020 j D R z m genericMarker)

private theorem ec60404_4710_1_9102 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 235397748201384994406399)) ec60404_4710_1_4337) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4337 Bool.true (nat_lit 235397748201384994406399) (ec60404_4710_1_9101 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9105 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4617 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4343 ec60404_4710_1_4617) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4343 ec60404_4710_1_4617 Bool.true Bool.true (ec60404_4710_1_9102 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9111 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4118 ec60404_4710_1_4079) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_8666 j D R z m tiny (ec60404_4710_1_8694 j D R z m tiny ht ht')

private theorem ec60404_4710_1_9112 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3088 ec60404_4710_1_3874) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8166 j D R z m tiny (ec60404_4710_1_8923 j D R z m tiny)

private theorem ec60404_4710_1_9113 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3088 ec60404_4710_1_3874) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_9112 j D R z m tiny (ec60404_4710_1_5313 j D R z genericMarker)

private theorem ec60404_4710_1_9114 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4715 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4541 ec60404_4710_1_4715) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4541 ec60404_4710_1_4715 Bool.false Bool.true (ec60404_4710_1_9111 j D R z m tiny ht ht')

private theorem ec60404_4710_1_9116 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 17786150979987340937611063990216343882719231999)) ec60404_4710_1_4316) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4316 Bool.true (nat_lit 17786150979987340937611063990216343882719231999) (ec60404_4710_1_9113 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_9118 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3079 ec60404_4710_1_3870) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8211 j D R z m tiny (ec60404_4710_1_8928 j D R z m tiny)

private theorem ec60404_4710_1_9119 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3079 ec60404_4710_1_3870) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9118 j D R z m tiny (ec60404_4710_1_4966 z)

private theorem ec60404_4710_1_9120 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4213 ec60404_4710_1_4587) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8501 j D R z m tiny (ec60404_4710_1_8872 j D R z m tiny)

private theorem ec60404_4710_1_9123 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 271395126037404494287278198092900755046374)) ec60404_4710_1_4301) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4301 Bool.true (nat_lit 271395126037404494287278198092900755046374) (ec60404_4710_1_9119 j D R z m tiny)

private theorem ec60404_4710_1_9125 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4675 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4315 ec60404_4710_1_4675) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4315 ec60404_4710_1_4675 Bool.true Bool.true (ec60404_4710_1_9123 j D R z m tiny)

private theorem ec60404_4710_1_9126 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4529 ec60404_4710_1_4554) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7602 j D R z m tiny (ec60404_4710_1_9022 j D R z m tiny)

private theorem ec60404_4710_1_9127 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3953 ec60404_4710_1_2751) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_8886 j D R z genericMarker m tiny (ec60404_4710_1_8512 j D R z m tiny)

private theorem ec60404_4710_1_9128 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4546 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4303 ec60404_4710_1_4546) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4303 ec60404_4710_1_4546 Bool.true Bool.true (ec60404_4710_1_9127 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_9133 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5386 m) (ec60404_4710_1_5314 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2910 ec60404_4710_1_3825) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8346 j D R z m tiny (ec60404_4710_1_8959 j D R z m tiny)

private theorem ec60404_4710_1_9134 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2910 ec60404_4710_1_3825) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9133 j D R z m tiny (ec60404_4710_1_5639 m)

private theorem ec60404_4710_1_9135 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 3591884585592422399)) ec60404_4710_1_4246) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4246 Bool.true (nat_lit 3591884585592422399) (ec60404_4710_1_9134 j D R z m tiny)

private theorem ec60404_4710_1_9136 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT ec60404_4710_1_364 ec60404_4710_1_1725 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2689 ec60404_4710_1_3859) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8463 j D R z m tiny (ec60404_4710_1_8934 j D R z m tiny)

private theorem ec60404_4710_1_9137 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2689 ec60404_4710_1_3859) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9136 j D R z m tiny ec60404_4710_1_4749

private theorem ec60404_4710_1_9138 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4680 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4261 ec60404_4710_1_4680) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4261 ec60404_4710_1_4680 Bool.true Bool.false (ec60404_4710_1_9135 j D R z m tiny)

private theorem ec60404_4710_1_9140 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 235397748201384994406399)) ec60404_4710_1_4224) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny ec60404_4710_1_4224 Bool.true (nat_lit 235397748201384994406399) (ec60404_4710_1_9137 j D R z m tiny)

private theorem ec60404_4710_1_9143 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4448 ec60404_4710_1_4478) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8867 j D R z m tiny (ec60404_4710_1_8675 j D R z m tiny)

private theorem ec60404_4710_1_9152 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3842 ec60404_4710_1_4147) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8960 j D R z m tiny (ec60404_4710_1_8570 j D R z m tiny)

private theorem ec60404_4710_1_9167 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3800 ec60404_4710_1_4020) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8996 j D R z m tiny (ec60404_4710_1_8803 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9179 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_3876 ec60404_4710_1_3823) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8930 j D R z m tiny (ec60404_4710_1_8970 j D R z m tiny)

private theorem ec60404_4710_1_9180 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4065 ec60404_4710_1_4556) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8724 j D R z m tiny (ec60404_4710_1_9077 j D R z m tiny)

private theorem ec60404_4710_1_9182 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4683 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4660 ec60404_4710_1_4683) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4660 ec60404_4710_1_4683 Bool.false Bool.false (ec60404_4710_1_9180 j D R z m tiny)

private theorem ec60404_4710_1_9185 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4605 ec60404_4710_1_4705) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8615 j D R z m tiny (ec60404_4710_1_9126 j D R z m tiny)

private theorem ec60404_4710_1_9186 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4765 ec60404_4710_1_4740) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4765 ec60404_4710_1_4740 Bool.false Bool.false (ec60404_4710_1_9185 j D R z m tiny)

private theorem ec60404_4710_1_9215 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4025 ec60404_4710_1_4513) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8788 j D R z m tiny (ec60404_4710_1_9152 j D R z m tiny)

private theorem ec60404_4710_1_9218 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_2779 ec60404_4710_1_4477) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8513 j D R z m tiny (ec60404_4710_1_9167 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4109 ec60404_4710_1_4428) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8544 j D R z m tiny (ec60404_4710_1_9179 j D R z m tiny)

private theorem ec60404_4710_1_9230 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4632 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4613 ec60404_4710_1_4632) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4613 ec60404_4710_1_4632 Bool.false Bool.false (ec60404_4710_1_9227 j D R z m tiny)

private theorem ec60404_4710_1_9234 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4357 ec60404_4710_1_4332) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9098 j D R z m genericMarker tiny (ec60404_4710_1_9100 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9246 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4315 ec60404_4710_1_4675) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9125 j D R z m tiny (ec60404_4710_1_9143 j D R z m tiny)

private theorem ec60404_4710_1_9261 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4660 ec60404_4710_1_4683) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9182 j D R z m tiny (ec60404_4710_1_9120 j D R z m tiny)

private theorem ec60404_4710_1_9269 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4303 ec60404_4710_1_4546) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9128 j D R z genericMarker m tiny (ec60404_4710_1_9218 j D R z m genericMarker_1 tiny)

private theorem ec60404_4710_1_9270 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4768 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4676 ec60404_4710_1_4768) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4676 ec60404_4710_1_4768 Bool.true Bool.false (ec60404_4710_1_9269 j D R z genericMarker m genericMarker_1 tiny)

private theorem ec60404_4710_1_9276 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4343 ec60404_4710_1_4617) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9105 j D R z m genericMarker tiny (ec60404_4710_1_9234 j D R z m genericMarker tiny)

private theorem ec60404_4710_1_9281 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4541 ec60404_4710_1_4715) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_9114 j D R z m tiny ht ht' (ec60404_4710_1_9246 j D R z m tiny)

private theorem ec60404_4710_1_9282 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4780 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4769 ec60404_4710_1_4780) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4769 ec60404_4710_1_4780 Bool.true Bool.true (ec60404_4710_1_9281 j D R z m tiny ht ht')

private theorem ec60404_4710_1_9289 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4613 ec60404_4710_1_4632) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9230 j D R z m tiny (ec60404_4710_1_9215 j D R z m tiny)

private theorem ec60404_4710_1_9313 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4765 ec60404_4710_1_4740) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9186 j D R z m tiny (ec60404_4710_1_9289 j D R z m tiny)

private theorem ec60404_4710_1_9314 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4676 ec60404_4710_1_4768) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9270 j D R z genericMarker m genericMarker_1 tiny (ec60404_4710_1_9261 j D R z m tiny)

private theorem ec60404_4710_1_9315 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4803 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4796 ec60404_4710_1_4803) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4796 ec60404_4710_1_4803 Bool.true Bool.false (ec60404_4710_1_9314 j D R z genericMarker m genericMarker_1 tiny)

private theorem ec60404_4710_1_9324 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4796 ec60404_4710_1_4803) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9315 j D R z genericMarker m genericMarker_1 tiny (ec60404_4710_1_9313 j D R z m tiny)

private theorem ec60404_4710_1_9325 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) ec60404_4710_1_4829 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add ec60404_4710_1_4824 ec60404_4710_1_4829) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny ec60404_4710_1_4824 ec60404_4710_1_4829 Bool.true Bool.true (ec60404_4710_1_9324 j D R z genericMarker m genericMarker_1 tiny)

private theorem ec60404_4710_1_9405 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) ec60404_4710_1_583 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232)) (Nat.mul n ec60404_4710_1_583) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5779 z m

private theorem ec60404_4710_1_9407 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5620 z m

private theorem ec60404_4710_1_9409 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_267 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5797 z m

private theorem ec60404_4710_1_9413 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_267 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5796 z m

private theorem ec60404_4710_1_9417 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_308 (ec60404_4710_1_5501 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6033 z m

private theorem ec60404_4710_1_9418 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5765 z m

private theorem ec60404_4710_1_9420 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_185 (ec60404_4710_1_4994 z) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6175 z m

private theorem ec60404_4710_1_9421 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5793 z m

private theorem ec60404_4710_1_9423 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_267 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6343 z m

private theorem ec60404_4710_1_9424 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5762 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5771 z m

private theorem ec60404_4710_1_9425 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5806 z m

private theorem ec60404_4710_1_9426 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5754 z m

private theorem ec60404_4710_1_9428 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) ec60404_4710_1_56 ec60404_4710_1_571 :=
  fun (z m : Nat) ↦ ec60404_4710_1_5889 z m

private theorem ec60404_4710_1_9429 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5763 z m

private theorem ec60404_4710_1_9431 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_491 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6382 z m

private theorem ec60404_4710_1_9433 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) ec60404_4710_1_232 ec60404_4710_1_517 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_517) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5813 z m

private theorem ec60404_4710_1_9434 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5790 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_4710_1_5805 z m

private theorem ec60404_4710_1_9438 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_4710_1_5767 z m

private theorem ec60404_4710_1_9439 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175961141252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175961141252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_150 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5634 z m

private theorem ec60404_4710_1_9442 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_491 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5753 z m

private theorem ec60404_4710_1_9445 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_196 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5766 z m

private theorem ec60404_4710_1_9446 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175961141252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175961141252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_150 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5631 z m

private theorem ec60404_4710_1_9447 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_196 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5758 z m

private theorem ec60404_4710_1_9448 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5612 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5612 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5612 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_4710_1_5642 z m

private theorem ec60404_4710_1_9449 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) ec60404_4710_1_41 (ec60404_4710_1_5579 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6045 z m

private theorem ec60404_4710_1_9451 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) ec60404_4710_1_218 (ec60404_4710_1_5559 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6082 z m

private theorem ec60404_4710_1_9452 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_491 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5746 z m

private theorem ec60404_4710_1_9453 :
    ∀ (z m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)))))))))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_5427 z m

private theorem ec60404_4710_1_9455 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5286 j D R z

private theorem ec60404_4710_1_9456 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5287 j D R z

private theorem ec60404_4710_1_9457 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_110 ec60404_4710_1_574 :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5270 j D R z

private theorem ec60404_4710_1_9460 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5276 j D R z

private theorem ec60404_4710_1_9461 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5289 j D R z

private theorem ec60404_4710_1_9462 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5724 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5724 j D R m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5724 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5724 j D R m) → @LE.le Real Real.instLE (ec60404_4710_1_5724 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5724 j D R m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5724 j D R m))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5818 j D R m

private theorem ec60404_4710_1_9467 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_209 (ec60404_4710_1_5028 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5265 j D R z

private theorem ec60404_4710_1_9473 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → @LE.le Real Real.instLE (ec60404_4710_1_5795 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE tiny (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5795 j D R m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE tiny (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5795 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → @LE.le Real Real.instLE tiny (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5795 j D R m) → @LE.le Real Real.instLE (ec60404_4710_1_5795 j D R m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5795 j D R m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5795 j D R m))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_5832 j D R m tiny

private theorem ec60404_4710_1_9475 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5326 j D R z genericMarker

private theorem ec60404_4710_1_9497 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6642 j D R z m tiny

private theorem ec60404_4710_1_9501 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6636 j D R z m tiny

private theorem ec60404_4710_1_9502 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5328 m)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6064 j D R z genericMarker m genericMarker_1

private theorem ec60404_4710_1_9503 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → @LE.le Real Real.instLE (ec60404_4710_1_5448 m) (ec60404_4710_1_9488 j D R m tiny) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec60404_4710_1_9488 j D R m tiny) (ec60404_4710_1_5448 m) h

private theorem ec60404_4710_1_9504 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5446 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_9488 j D R m tiny)) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ ec60404_4710_1_5500 m (ec60404_4710_1_9488 j D R m tiny) (ec60404_4710_1_9503 j D R m tiny h) (ec60404_4710_1_6688 m)

private theorem ec60404_4710_1_9505 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9488 j D R m tiny) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ ec60404_4710_1_5499 m (ec60404_4710_1_9488 j D R m tiny) (ec60404_4710_1_6688 m) (ec60404_4710_1_9503 j D R m tiny h)

private theorem ec60404_4710_1_9506 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) tiny (ec60404_4710_1_5795 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5795 j D R m))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ (ec60404_4710_1_9473 j D R m tiny).2.2.2.2.2.1 (ec60404_4710_1_9505 j D R m tiny h)

private theorem ec60404_4710_1_9507 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9458 j D R m) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_9458 j D R m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_9458 j D R m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec60404_4710_1_9488 j D R m tiny) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec60404_4710_1_9473 j D R m tiny).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero tiny ht)) (ec60404_4710_1_9505 j D R m tiny h))

private theorem ec60404_4710_1_9508 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5724 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5724 j D R m))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ (ec60404_4710_1_9462 j D R m).2.2.2.2.2.1 (ec60404_4710_1_9507 j D R m tiny ht h)

private theorem ec60404_4710_1_9509 :
    ∀ (j D : Nat) (R : Real) (m : Nat) (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5567 j m) (ec60404_4710_1_5412 j D R m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5567 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5412 j D R m))) :=
  fun (j D : Nat) (R : Real) (m : Nat) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5567 j m) (ec60404_4710_1_5412 j D R m)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_9464 j D R m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_9464 j D R m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec60404_4710_1_9458 j D R m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec60404_4710_1_9462 j D R m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_5296 j m)).1) (ec60404_4710_1_9507 j D R m tiny ht h)))

private theorem ec60404_4710_1_9551 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_267 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9409 z m

private theorem ec60404_4710_1_9553 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_491 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9452 z m

private theorem ec60404_4710_1_9555 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) ec60404_4710_1_218 (ec60404_4710_1_5559 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9451 z m

private theorem ec60404_4710_1_9556 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9429 z m

private theorem ec60404_4710_1_9557 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9421 z m

private theorem ec60404_4710_1_9558 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) ec60404_4710_1_41 (ec60404_4710_1_5579 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9449 z m

private theorem ec60404_4710_1_9559 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) ec60404_4710_1_583 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232)) (Nat.mul n ec60404_4710_1_583) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9405 z m

private theorem ec60404_4710_1_9560 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5762 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9424 z m

private theorem ec60404_4710_1_9561 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9426 z m

private theorem ec60404_4710_1_9565 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175961141252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175961141252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_150 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9439 z m

private theorem ec60404_4710_1_9566 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_196 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9445 z m

private theorem ec60404_4710_1_9567 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_308 (ec60404_4710_1_5501 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9417 z m

private theorem ec60404_4710_1_9568 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_267 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9413 z m

private theorem ec60404_4710_1_9569 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9407 z m

private theorem ec60404_4710_1_9573 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_491 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9431 z m

private theorem ec60404_4710_1_9574 :
    ∀ (z m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4896 z) → @LE.le Real Real.instLE (ec60404_4710_1_4896 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5290 m) → @LE.le Real Real.instLE (ec60404_4710_1_5290 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_4896 z) (ec60404_4710_1_5290 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5290 m)))))))))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9453 z m

private theorem ec60404_4710_1_9575 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_267 (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9423 z m

private theorem ec60404_4710_1_9577 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175961141252) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175961141252) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_150 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9446 z m

private theorem ec60404_4710_1_9579 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5790 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_4710_1_9434 z m

private theorem ec60404_4710_1_9581 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_491 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9442 z m

private theorem ec60404_4710_1_9582 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9425 z m

private theorem ec60404_4710_1_9583 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5750 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5750 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_4710_1_9438 z m

private theorem ec60404_4710_1_9584 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_196 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9447 z m

private theorem ec60404_4710_1_9585 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5612 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5612 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5612 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ ec60404_4710_1_9448 z m

private theorem ec60404_4710_1_9586 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) ec60404_4710_1_185 (ec60404_4710_1_4994 z) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9420 z m

private theorem ec60404_4710_1_9587 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) ec60404_4710_1_232 ec60404_4710_1_517 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5790 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_517) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9433 z m

private theorem ec60404_4710_1_9589 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_9418 z m

private theorem ec60404_4710_1_9592 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) ec60404_4710_1_56 ec60404_4710_1_571 :=
  fun (z m : Nat) ↦ ec60404_4710_1_9428 z m

private theorem ec60404_4710_1_9593 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_209 (ec60404_4710_1_5028 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_9467 j D R z

private theorem ec60404_4710_1_9595 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_9455 j D R z

private theorem ec60404_4710_1_9596 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_9460 j D R z

private theorem ec60404_4710_1_9598 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_289 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_9456 j D R z

private theorem ec60404_4710_1_9599 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5098 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_9461 j D R z

private theorem ec60404_4710_1_9600 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) ec60404_4710_1_110 ec60404_4710_1_574 :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_9457 j D R z

private theorem ec60404_4710_1_9608 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9497 j D R z m tiny

private theorem ec60404_4710_1_9609 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6631 j D R z m tiny) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9501 j D R z m tiny

private theorem ec60404_4710_1_9610_q847_oai :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec60404_4710_1_5248 m) (ec60404_4710_1_9419 j m) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_9578 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec60404_4710_1_9443 j m)) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) (h : Not (ec60404_4710_1_174 (ec60404_4710_1_5809 j D R m tiny) (ec60404_4710_1_5448 m))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec60404_4710_1_5248 m) (ec60404_4710_1_9419 j m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 8) (ec60404_4710_1_9578 z m) (ec60404_4710_1_9443 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6990774909668588788497175961141252) ec60404_4710_1_150 (ec60404_4710_1_5556 z m) (Nat.add ec60404_4710_1_971 ec60404_4710_1_701) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9562 z m) (nat_lit 0) ec60404_4710_1_518 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_9570 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM
    (ec60404_4710_1_9570 z m) (ec60404_4710_1_9578 z m) ec60404_4710_1_518 (ec60404_4710_1_9577 z m ec60404_4710_1_56 (ec60404_4710_1_9578 z m) ec60404_4710_1_571 (ec60404_4710_1_9569 z m))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_9570 z m) ec60404_4710_1_971 ec60404_4710_1_701 Bool.true Bool.true (ec60404_4710_1_9585 z m (ec60404_4710_1_9578 z m) ec60404_4710_1_505 ec60404_4710_1_463 ec60404_4710_1_485 (ec60404_4710_1_9565 z m ec60404_4710_1_56 (ec60404_4710_1_9578 z m) ec60404_4710_1_571 (ec60404_4710_1_9569 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_9570 z m) ec60404_4710_1_232 ec60404_4710_1_338 (nat_lit 1747693727417147197124293990285312) (ec60404_4710_1_9565 z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6990774909668588788497175961141252)) (ec60404_4710_1_9592 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6990774909668588788497175965597700) ec60404_4710_1_267 (ec60404_4710_1_5770 z m) (Nat.add ec60404_4710_1_1209 ec60404_4710_1_1486) (ec60404_4710_1_9578 z m) ec60404_4710_1_505 (ec60404_4710_1_401 ec60404_4710_1_63) ec60404_4710_1_673 (ec60404_4710_1_9551 z m ec60404_4710_1_63 (ec60404_4710_1_9578 z m) ec60404_4710_1_550 (ec60404_4710_1_9555 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_4710_1_9576 z m) ec60404_4710_1_366 ec60404_4710_1_673 (ec60404_4710_1_9587 z m (nat_lit 1747693727417147197124293990285312)
    (ec60404_4710_1_9575 z m))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_9576 z m) ec60404_4710_1_1209 ec60404_4710_1_1486 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_9576 z m) ec60404_4710_1_1114 Bool.true (nat_lit 65535) (ec60404_4710_1_9579 z m ec60404_4710_1_370 (ec60404_4710_1_9563 z m) ec60404_4710_1_575 ec60404_4710_1_726 (ec60404_4710_1_9582 z m ec60404_4710_1_232 ec60404_4710_1_425 (nat_lit 26667689932512622026432708608) (ec60404_4710_1_9568 z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6990774909668588788497175965597700)) (ec60404_4710_1_6237 z m))) (ec60404_4710_1_9551 z m ec60404_4710_1_218 (ec60404_4710_1_9563 z m) (ec60404_4710_1_9590 z m) (ec60404_4710_1_9557 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec60404_4710_1_370 (ec60404_4710_1_9564 z m) (ec60404_4710_1_9563 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106670759730050488105730834444) ec60404_4710_1_491 (ec60404_4710_1_5720 z m) (Nat.add ec60404_4710_1_1163 ec60404_4710_1_2399) ec60404_4710_1_370 (ec60404_4710_1_9564 z m) (Nat.mul (nat_lit 26667689932512622026432708608) ec60404_4710_1_565) (ec60404_4710_1_534 ec60404_4710_1_308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_9550 z m) ec60404_4710_1_232 ec60404_4710_1_565 (nat_lit 26667689932512622026432708608) (ec60404_4710_1_9553 z m (nat_lit 1) ec60404_4710_1_232
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106670759730050488105730834444)) (ec60404_4710_1_6248 z m))) (ec60404_4710_1_9581 z m ec60404_4710_1_308 (ec60404_4710_1_9564 z m) (ec60404_4710_1_9572 z m) (ec60404_4710_1_9561 z m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_9556 z m ec60404_4710_1_1163 ec60404_4710_1_2399 Bool.true Bool.true (ec60404_4710_1_9583 z m ec60404_4710_1_394 (ec60404_4710_1_4958 z) ec60404_4710_1_736 ec60404_4710_1_767 (ec60404_4710_1_9559 z m (nat_lit 51983810243429054467276800) (ec60404_4710_1_9573 z m)) (ec60404_4710_1_9553 z m ec60404_4710_1_126 (ec60404_4710_1_4958 z) ec60404_4710_1_633 (ec60404_4710_1_9586 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 207935240973716217869107376) ec60404_4710_1_312 (ec60404_4710_1_5050 z) (Nat.add ec60404_4710_1_1198 ec60404_4710_1_1183) ec60404_4710_1_394 (ec60404_4710_1_4958 z) (Nat.mul (nat_lit 51983810243429054467276800) ec60404_4710_1_512) (ec60404_4710_1_362 ec60404_4710_1_103) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5074 z) ec60404_4710_1_232 ec60404_4710_1_512 (nat_lit 51983810243429054467276800) (ec60404_4710_1_5081 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 207935240973716217869107376)) (ec60404_4710_1_5148 z))) (ec60404_4710_1_5072 z ec60404_4710_1_103 (ec60404_4710_1_4958 z) ec60404_4710_1_581 (ec60404_4710_1_5133 z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum
    (ec60404_4710_1_5074 z) ec60404_4710_1_1198 ec60404_4710_1_1183 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5074 z) ec60404_4710_1_1131 Bool.true (nat_lit 42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5074 z) ec60404_4710_1_380 (ec60404_4710_1_4928 z) ec60404_4710_1_653 ec60404_4710_1_785 (ec60404_4710_1_5083 z ec60404_4710_1_232 ec60404_4710_1_471 (nat_lit 1208925819614629173657600) (ec60404_4710_1_5072 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 207935240973716217869107376)) (ec60404_4710_1_5148 z))) (ec60404_4710_1_5081 z ec60404_4710_1_211 (ec60404_4710_1_4928 z) (ec60404_4710_1_4992 z) (ec60404_4710_1_5075 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516699086852) ec60404_4710_1_341 (ec60404_4710_1_5052 z) (Nat.add ec60404_4710_1_1203 ec60404_4710_1_1501) ec60404_4710_1_380 (ec60404_4710_1_4928 z) (Nat.mul (nat_lit 1208925819614629173657600) ec60404_4710_1_473) (ec60404_4710_1_391 ec60404_4710_1_97) (ec60404_4710_1_5094 z (nat_lit 1208925819614629173657600) (ec60404_4710_1_5155 z)) (ec60404_4710_1_5078 z ec60404_4710_1_97 (ec60404_4710_1_4928 z) ec60404_4710_1_612 (ec60404_4710_1_5131 z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5070 z) ec60404_4710_1_1203 ec60404_4710_1_1501 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5070 z) ec60404_4710_1_1140 Bool.true
    (nat_lit 65535) (ec60404_4710_1_5089 z ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_622 ec60404_4710_1_741 (ec60404_4710_1_5084 z ec60404_4710_1_232 ec60404_4710_1_481 (nat_lit 18446744073709551616) (ec60404_4710_1_5078 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec60404_4710_1_5145 z))) (ec60404_4710_1_5082 z ec60404_4710_1_154 (ec60404_4710_1_4948 z) (ec60404_4710_1_4968 z) (ec60404_4710_1_5067 z)) (ec60404_4710_1_9475 j D R z genericMarker))) (ec60404_4710_1_5089 z (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_823 ec60404_4710_1_1074 (ec60404_4710_1_5084 z (ec60404_4710_1_4948 z) ec60404_4710_1_737 (nat_lit 65536) (ec60404_4710_1_5078 z ec60404_4710_1_154 (ec60404_4710_1_4948 z) (ec60404_4710_1_4968 z) (ec60404_4710_1_5067 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5070 z) (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_623 ec60404_4710_1_638 (ec60404_4710_1_5082 z ec60404_4710_1_97 (ec60404_4710_1_4928 z) ec60404_4710_1_612 (ec60404_4710_1_5131 z)) (ec60404_4710_1_5094 z (nat_lit 1048576) (ec60404_4710_1_5155 z))) (ec60404_4710_1_5313 j D R z genericMarker)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5074 z) (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_831 ec60404_4710_1_655 (ec60404_4710_1_5083 z (ec60404_4710_1_4928 z) ec60404_4710_1_769 (nat_lit 43) (ec60404_4710_1_5072 z ec60404_4710_1_211
    (ec60404_4710_1_4928 z) (ec60404_4710_1_4992 z) (ec60404_4710_1_5075 z))) (ec60404_4710_1_5081 z ec60404_4710_1_103 (ec60404_4710_1_4958 z) ec60404_4710_1_581 (ec60404_4710_1_5133 z)) (ec60404_4710_1_4988 z))))) (ec60404_4710_1_9556 z m ec60404_4710_1_1248 ec60404_4710_1_1715 Bool.true Bool.false (ec60404_4710_1_9583 z m ec60404_4710_1_358 (ec60404_4710_1_5353 m) ec60404_4710_1_721 ec60404_4710_1_832 (ec60404_4710_1_9559 z m (nat_lit 26615706122269192971965431808) (ec60404_4710_1_9573 z m)) (ec60404_4710_1_9553 z m ec60404_4710_1_185 (ec60404_4710_1_5353 m) (ec60404_4710_1_4994 z) (ec60404_4710_1_9567 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec60404_4710_1_358 (ec60404_4710_1_5395 m) (ec60404_4710_1_5353 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106462824489076771887861727244) ec60404_4710_1_441 (ec60404_4710_1_5749 m) (Nat.add ec60404_4710_1_1159 ec60404_4710_1_2180) ec60404_4710_1_358 (ec60404_4710_1_5395 m) (Nat.mul (nat_lit 26615706122269192971965431808) ec60404_4710_1_694) (ec60404_4710_1_536 ec60404_4710_1_171) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5780 m) ec60404_4710_1_232 ec60404_4710_1_694 (nat_lit 26615706122269192971965431808) (ec60404_4710_1_5772 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106462824489076771887861727244)) (ec60404_4710_1_6339 m))) (ec60404_4710_1_5774 m ec60404_4710_1_171 (ec60404_4710_1_5395 m) (ec60404_4710_1_5374 m)
    (ec60404_4710_1_6060 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5785 m ec60404_4710_1_1159 ec60404_4710_1_2180 Bool.true Bool.true (ec60404_4710_1_5782 m ec60404_4710_1_358 (ec60404_4710_1_5231 m) ec60404_4710_1_765 ec60404_4710_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5780 m) ec60404_4710_1_232 ec60404_4710_1_600 (nat_lit 26615706122269192971965431808) (ec60404_4710_1_5774 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106462824489076771887861727244)) (ec60404_4710_1_6339 m))) (ec60404_4710_1_5772 m ec60404_4710_1_48 (ec60404_4710_1_5231 m) ec60404_4710_1_620 (ec60404_4710_1_6230 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106462824489076771887866183684) ec60404_4710_1_292 (ec60404_4710_1_5618 m) (Nat.add ec60404_4710_1_1200 ec60404_4710_1_1503) ec60404_4710_1_358 (ec60404_4710_1_5231 m) (Nat.mul (nat_lit 26615706122269192971965431808) ec60404_4710_1_484) (ec60404_4710_1_404 ec60404_4710_1_118) (ec60404_4710_1_5710 m (nat_lit 26615706122269192971965431808) (ec60404_4710_1_6142 m)) (ec60404_4710_1_5673 m ec60404_4710_1_118 (ec60404_4710_1_5231 m) ec60404_4710_1_642 (ec60404_4710_1_5941 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5662 m) ec60404_4710_1_1200 ec60404_4710_1_1503 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5662 m) ec60404_4710_1_1127 Bool.true
    (nat_lit 65535) (ec60404_4710_1_5687 m ec60404_4710_1_406 (ec60404_4710_1_5321 m) ec60404_4710_1_618 ec60404_4710_1_739 (ec60404_4710_1_5685 m ec60404_4710_1_232 ec60404_4710_1_455 (nat_lit 406123445469195449401344) (ec60404_4710_1_5673 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106462824489076771887866183684)) (ec60404_4710_1_6050 m))) (ec60404_4710_1_5665 m ec60404_4710_1_206 (ec60404_4710_1_5321 m) (ec60404_4710_1_5385 m) (ec60404_4710_1_5661 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1624493781876781802061828) ec60404_4710_1_288 (ec60404_4710_1_5688 m) (Nat.add ec60404_4710_1_1206 ec60404_4710_1_1489) ec60404_4710_1_406 (ec60404_4710_1_5321 m) (Nat.mul (nat_lit 406123445469195449401344) ec60404_4710_1_428) (ec60404_4710_1_389 ec60404_4710_1_7) (ec60404_4710_1_5751 m (nat_lit 406123445469195449401344) (ec60404_4710_1_6223 m)) (ec60404_4710_1_5722 m ec60404_4710_1_7 (ec60404_4710_1_5321 m) ec60404_4710_1_664 (ec60404_4710_1_5998 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5721 m) ec60404_4710_1_1206 ec60404_4710_1_1489 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5721 m) ec60404_4710_1_1148 Bool.true (nat_lit 65535) (ec60404_4710_1_5727 m ec60404_4710_1_402 (ec60404_4710_1_5382 m) ec60404_4710_1_582 ec60404_4710_1_755 (ec60404_4710_1_5735 m ec60404_4710_1_232 ec60404_4710_1_480 (nat_lit 6196951987750174720)
    (ec60404_4710_1_5722 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1624493781876781802061828)) (ec60404_4710_1_6125 m))) (ec60404_4710_1_5716 m ec60404_4710_1_153 (ec60404_4710_1_5382 m) (ec60404_4710_1_5447 m) (ec60404_4710_1_5714 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec60404_4710_1_402 (ec60404_4710_1_9594 j D R z) (ec60404_4710_1_5382 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24787807951004893188) ec60404_4710_1_289 (ec60404_4710_1_5087 j D R z) (Nat.add ec60404_4710_1_1199 ec60404_4710_1_1195) ec60404_4710_1_402 (ec60404_4710_1_9594 j D R z) (Nat.mul (nat_lit 6196951987750174720) ec60404_4710_1_427) (ec60404_4710_1_374 ec60404_4710_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_9601 j D R z) ec60404_4710_1_232 ec60404_4710_1_427 (nat_lit 6196951987750174720) (ec60404_4710_1_9598 j D R z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24787807951004893188)) (ec60404_4710_1_9600 j D R z))) (ec60404_4710_1_9596 j D R z ec60404_4710_1_110 (ec60404_4710_1_9594 j D R z) ec60404_4710_1_574 (ec60404_4710_1_9593 j D R z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_9601 j D R z) ec60404_4710_1_1199 ec60404_4710_1_1195 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_9601 j D R z) ec60404_4710_1_1136 Bool.true
    (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_9601 j D R z) ec60404_4710_1_385 (ec60404_4710_1_4896 z) ec60404_4710_1_680 ec60404_4710_1_764 (ec60404_4710_1_9599 j D R z ec60404_4710_1_232 ec60404_4710_1_411 (nat_lit 5909873950720) (ec60404_4710_1_9596 j D R z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24787807951004893188)) (ec60404_4710_1_9600 j D R z))) (ec60404_4710_1_9598 j D R z ec60404_4710_1_209 (ec60404_4710_1_4896 z) (ec60404_4710_1_9597 j D R z) (ec60404_4710_1_9595 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 23639500259332) ec60404_4710_1_295 (ec60404_4710_1_5053 z) (Nat.add ec60404_4710_1_1202 ec60404_4710_1_1507) ec60404_4710_1_385 (ec60404_4710_1_4896 z) (Nat.mul (nat_lit 5909873950720) ec60404_4710_1_508) (ec60404_4710_1_407 ec60404_4710_1_88) (ec60404_4710_1_5093 z (nat_lit 5909873950720) (ec60404_4710_1_5154 z)) (ec60404_4710_1_5064 z ec60404_4710_1_88 (ec60404_4710_1_4896 z) ec60404_4710_1_603 (ec60404_4710_1_5134 z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5079 z) ec60404_4710_1_1202 ec60404_4710_1_1507 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5079 z) ec60404_4710_1_1150 Bool.true (nat_lit 65535) (ec60404_4710_1_5085 z ec60404_4710_1_368 (ec60404_4710_1_4958 z) ec60404_4710_1_687 ec60404_4710_1_798 (ec60404_4710_1_5088 z ec60404_4710_1_232 ec60404_4710_1_435
    (nat_lit 90177536) (ec60404_4710_1_5064 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23639500259332)) (ec60404_4710_1_5146 z))) (ec60404_4710_1_5076 z ec60404_4710_1_192 (ec60404_4710_1_4958 z) (ec60404_4710_1_4973 z) (ec60404_4710_1_5063 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 360710320) ec60404_4710_1_330 (ec60404_4710_1_5049 z) (Nat.add ec60404_4710_1_1207 ec60404_4710_1_1182) ec60404_4710_1_368 (ec60404_4710_1_4958 z) (Nat.mul (nat_lit 90177536) ec60404_4710_1_438) (ec60404_4710_1_363 ec60404_4710_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5065 z) ec60404_4710_1_232 ec60404_4710_1_438 (nat_lit 90177536) (ec60404_4710_1_5077 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360710320)) (ec60404_4710_1_5149 z))) (ec60404_4710_1_5080 z ec60404_4710_1_25 (ec60404_4710_1_4958 z) ec60404_4710_1_604 (ec60404_4710_1_5132 z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5065 z) ec60404_4710_1_1207 ec60404_4710_1_1182 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5065 z) ec60404_4710_1_1113 Bool.true (nat_lit 42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5065 z) ec60404_4710_1_393 (ec60404_4710_1_4928 z) ec60404_4710_1_681 ec60404_4710_1_797 (ec60404_4710_1_5086 z ec60404_4710_1_232 ec60404_4710_1_423
    (nat_lit 2097152) (ec60404_4710_1_5080 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360710320)) (ec60404_4710_1_5149 z))) (ec60404_4710_1_5077 z ec60404_4710_1_155 (ec60404_4710_1_4928 z) (ec60404_4710_1_4998 z) (ec60404_4710_1_5068 z)) (ec60404_4710_1_4909 j D R (ec60404_4710_1_4928 z) (ec60404_4710_1_4927 j D R) (ec60404_4710_1_5322 j D R z genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5065 z) (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_870 ec60404_4710_1_606 (ec60404_4710_1_5086 z (ec60404_4710_1_4928 z) ec60404_4710_1_763 (nat_lit 43) (ec60404_4710_1_5080 z ec60404_4710_1_155 (ec60404_4710_1_4928 z) (ec60404_4710_1_4998 z) (ec60404_4710_1_5068 z))) (ec60404_4710_1_5077 z ec60404_4710_1_25 (ec60404_4710_1_4958 z) ec60404_4710_1_604 (ec60404_4710_1_5132 z)) (ec60404_4710_1_4988 z)))))) (ec60404_4710_1_5085 z (ec60404_4710_1_4983 z) (ec60404_4710_1_4947 z) ec60404_4710_1_865 ec60404_4710_1_1068 (ec60404_4710_1_5088 z (ec60404_4710_1_4958 z) ec60404_4710_1_789 (nat_lit 65536) (ec60404_4710_1_5064 z ec60404_4710_1_192 (ec60404_4710_1_4958 z) (ec60404_4710_1_4973 z) (ec60404_4710_1_5063 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5079 z) (ec60404_4710_1_4896 z) ec60404_4710_1_379 ec60404_4710_1_660 ec60404_4710_1_595 (ec60404_4710_1_5076 z ec60404_4710_1_88 (ec60404_4710_1_4896 z) ec60404_4710_1_603 (ec60404_4710_1_5134 z)) (ec60404_4710_1_5093 z
    (nat_lit 1048576) (ec60404_4710_1_5154 z))) (ec60404_4710_1_5054 z)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_9601 j D R z) (ec60404_4710_1_4955 z) (ec60404_4710_1_9594 j D R z) ec60404_4710_1_869 ec60404_4710_1_656 (ec60404_4710_1_9599 j D R z (ec60404_4710_1_4896 z) ec60404_4710_1_750 (nat_lit 1048576) (ec60404_4710_1_9596 j D R z ec60404_4710_1_209 (ec60404_4710_1_4896 z) (ec60404_4710_1_9597 j D R z) (ec60404_4710_1_9595 j D R z))) (ec60404_4710_1_9598 j D R z ec60404_4710_1_110 (ec60404_4710_1_9594 j D R z) ec60404_4710_1_574 (ec60404_4710_1_9593 j D R z)) (ec60404_4710_1_5268 j D R z)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec60404_4710_1_9594 j D R z) (ec60404_4710_1_5382 m) (ec60404_4710_1_6008 j D R z m genericMarker_1))))) (ec60404_4710_1_5727 m (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_811 ec60404_4710_1_1053 (ec60404_4710_1_5735 m (ec60404_4710_1_5382 m) ec60404_4710_1_774 (nat_lit 65536) (ec60404_4710_1_5722 m ec60404_4710_1_153 (ec60404_4710_1_5382 m) (ec60404_4710_1_5447 m) (ec60404_4710_1_5714 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5721 m) (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_548 ec60404_4710_1_560 (ec60404_4710_1_5716 m ec60404_4710_1_7 (ec60404_4710_1_5321 m) ec60404_4710_1_664 (ec60404_4710_1_5998 m)) (ec60404_4710_1_5751 m (nat_lit 1048576) (ec60404_4710_1_6223 m))) (ec60404_4710_1_6073 j D R z m genericMarker_1)))))) (ec60404_4710_1_5687 m
    (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_820 ec60404_4710_1_1050 (ec60404_4710_1_5685 m (ec60404_4710_1_5321 m) ec60404_4710_1_745 (nat_lit 65536) (ec60404_4710_1_5673 m ec60404_4710_1_206 (ec60404_4710_1_5321 m) (ec60404_4710_1_5385 m) (ec60404_4710_1_5661 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5662 m) (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_652 ec60404_4710_1_667 (ec60404_4710_1_5665 m ec60404_4710_1_118 (ec60404_4710_1_5231 m) ec60404_4710_1_642 (ec60404_4710_1_5941 m)) (ec60404_4710_1_5710 m (nat_lit 1048576) (ec60404_4710_1_6142 m))) (ec60404_4710_1_6020 j D R z m genericMarker_1))))) (ec60404_4710_1_5785 m ec60404_4710_1_978 ec60404_4710_1_1692 Bool.true Bool.false (ec60404_4710_1_5782 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5257 m) (nat_lit 0) ec60404_4710_1_929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5780 m)) (ec60404_4710_1_5772 m ec60404_4710_1_300 (ec60404_4710_1_5257 m) (ec60404_4710_1_5650 m) (ec60404_4710_1_5781 m)) (ec60404_4710_1_5472 m (ec60404_4710_1_5450 m (ec60404_4710_1_5926 j D R z m genericMarker_1) (ec60404_4710_1_5511 m)) (ec60404_4710_1_5653 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5780 m) (ec60404_4710_1_5282 m (ec60404_4710_1_5257 m)) (ec60404_4710_1_5395 m) ec60404_4710_1_1263 ec60404_4710_1_815 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5780 m) (ec60404_4710_1_5231 m)
    (ec60404_4710_1_5257 m) ec60404_4710_1_727 ec60404_4710_1_924 (ec60404_4710_1_5774 m ec60404_4710_1_48 (ec60404_4710_1_5231 m) ec60404_4710_1_620 (ec60404_4710_1_6230 m)) (ec60404_4710_1_5774 m ec60404_4710_1_300 (ec60404_4710_1_5257 m) (ec60404_4710_1_5650 m) (ec60404_4710_1_5781 m))) (ec60404_4710_1_5772 m ec60404_4710_1_171 (ec60404_4710_1_5395 m) (ec60404_4710_1_5374 m) (ec60404_4710_1_6060 m)) ((ec60404_4710_1_5367 m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_4710_1_6022 j D R z m genericMarker_1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5353 m) (ec60404_4710_1_5395 m) (ec60404_4710_1_5635 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_9550 z m) (ec60404_4710_1_4964 z (ec60404_4710_1_5353 m)) (ec60404_4710_1_9564 z m) ec60404_4710_1_1227 ec60404_4710_1_899 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_9550 z m) (ec60404_4710_1_4958 z) (ec60404_4710_1_5353 m) ec60404_4710_1_761 ec60404_4710_1_861 (ec60404_4710_1_9581 z m ec60404_4710_1_126 (ec60404_4710_1_4958 z) ec60404_4710_1_633 (ec60404_4710_1_9586 z m)) (ec60404_4710_1_9581 z m ec60404_4710_1_185 (ec60404_4710_1_5353 m) (ec60404_4710_1_4994 z) (ec60404_4710_1_9567 z m))) (ec60404_4710_1_9553 z m ec60404_4710_1_308 (ec60404_4710_1_9564 z m) (ec60404_4710_1_9572 z m) (ec60404_4710_1_9561 z m)) ((ec60404_4710_1_9574 z m).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9580 z m)
    (ec60404_4710_1_9554 z m) (ec60404_4710_1_9502 j D R z genericMarker m genericMarker_1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_9554 z m) (ec60404_4710_1_9580 z m) (ec60404_4710_1_5924 z m)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_9563 z m) (ec60404_4710_1_9564 z m) (ec60404_4710_1_5410 z m))))) (ec60404_4710_1_9579 z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_9563 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_9562 z m) ec60404_4710_1_379) ec60404_4710_1_833 ec60404_4710_1_1061 (ec60404_4710_1_9582 z m (ec60404_4710_1_9563 z m) ec60404_4710_1_735 (nat_lit 65536) (ec60404_4710_1_9568 z m ec60404_4710_1_218 (ec60404_4710_1_9563 z m) (ec60404_4710_1_9590 z m) (ec60404_4710_1_9557 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_9576 z m) (ec60404_4710_1_9562 z m) ec60404_4710_1_379 ec60404_4710_1_676 ec60404_4710_1_578 (ec60404_4710_1_9568 z m ec60404_4710_1_63 (ec60404_4710_1_9578 z m) ec60404_4710_1_550 (ec60404_4710_1_9555 z m)) (ec60404_4710_1_9587 z m (nat_lit 1048576) (ec60404_4710_1_9575 z m))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_9578 z m)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec60404_4710_1_196 (ec60404_4710_1_5733 z m) (Nat.add ec60404_4710_1_651 ec60404_4710_1_932) (ec60404_4710_1_9578 z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec60404_4710_1_224 (nat_lit 1)) (nat_lit 0) (ec60404_4710_1_9584 z m (nat_lit 1) (ec60404_4710_1_9578 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec60404_4710_1_9558 z m)) (ec60404_4710_1_9560 z m) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_9571 z m) ec60404_4710_1_651 ec60404_4710_1_932 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_9571 z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_9554 z m) (nat_lit 0) ec60404_4710_1_446 (ec60404_4710_1_9560 z m) (ec60404_4710_1_9584 z m ec60404_4710_1_41 (ec60404_4710_1_9554 z m) (ec60404_4710_1_9552 z m) (ec60404_4710_1_9589 z m)) ((ec60404_4710_1_9574 z m).1 (ec60404_4710_1_5004 z) (ec60404_4710_1_5294 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_9571 z m) (ec60404_4710_1_9578 z m) (ec60404_4710_1_5381 z m) ec60404_4710_1_268 ec60404_4710_1_521 (ec60404_4710_1_9566 z m (nat_lit 1) (ec60404_4710_1_9578 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec60404_4710_1_9558 z m)) (ec60404_4710_1_9566 z m ec60404_4710_1_41 (ec60404_4710_1_9554 z m) (ec60404_4710_1_9552 z m) (ec60404_4710_1_9589 z m)) (ec60404_4710_1_5406 z m))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_9570 z m) ec60404_4710_1_497 Bool.true (nat_lit 1747693727417147197124293990285311) (ec60404_4710_1_9585 z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232
    (nat_lit 0) ec60404_4710_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_9570 z m)) (ec60404_4710_1_9577 z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6990774909668588788497175961141252)) (ec60404_4710_1_9592 z m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec60404_4710_1_8313 j D R z m tiny (ec60404_4710_1_9325 j D R z genericMarker m genericMarker_1 tiny (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4811 ec60404_4710_1_4814 Bool.true Bool.true (ec60404_4710_1_9282 j D R z m tiny ht ht' (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4704 ec60404_4710_1_4700 Bool.true Bool.true (ec60404_4710_1_8876 j D R z m tiny (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4253 ec60404_4710_1_4322 Bool.false Bool.true (ec60404_4710_1_9608 j D R z m tiny ec60404_4710_1_4241 Bool.false (nat_lit 26214399) (ec60404_4710_1_8069 j D R z m tiny (ec60404_4710_1_9504 j D R m tiny h))) (ec60404_4710_1_9116 j D R z genericMarker m tiny))) (ec60404_4710_1_9276 j D R z m genericMarker_1 tiny))) (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4786 ec60404_4710_1_4759 Bool.true Bool.true (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4719 ec60404_4710_1_4714 Bool.true Bool.true (ec60404_4710_1_9138 j D R z m tiny (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4424 ec60404_4710_1_4519 Bool.false Bool.false (ec60404_4710_1_9608 j D R z m tiny ec60404_4710_1_4417 Bool.false (nat_lit 26214399)
    (ec60404_4710_1_8947 j D R z m tiny (ec60404_4710_1_9506 j D R m tiny h))) (ec60404_4710_1_8195 j D hj R z m tiny))) (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4459 ec60404_4710_1_4642 Bool.false Bool.true (ec60404_4710_1_9608 j D R z m tiny ec60404_4710_1_4455 Bool.false (nat_lit 26214399) (ec60404_4710_1_8871 j D R z m tiny (ec60404_4710_1_9508 j D R m tiny ht h))) (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4493 ec60404_4710_1_4230 Bool.false Bool.true (ec60404_4710_1_9608 j D R z m tiny ec60404_4710_1_4491 Bool.false (nat_lit 26214399) (ec60404_4710_1_8659 j D R z m tiny (ec60404_4710_1_9509 j D R m tiny ht h))) (ec60404_4710_1_9140 j D R z m tiny)))) (ec60404_4710_1_9302_q847 j D hj hd R hr z genericMarker m genericMarker_1 tiny (ec60404_4710_1_9609 j D R z m tiny ec60404_4710_1_4031 ec60404_4710_1_4563 Bool.true Bool.true (ec60404_4710_1_9608 j D R z m tiny ec60404_4710_1_4022 Bool.true (nat_lit 6850976153599) (ec60404_4710_1_8727 j D R z m tiny h_1)) (ec60404_4710_1_9308_q847 j D hj R z genericMarker m genericMarker_1 tiny)))))))

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9610_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9610_q847_oai
