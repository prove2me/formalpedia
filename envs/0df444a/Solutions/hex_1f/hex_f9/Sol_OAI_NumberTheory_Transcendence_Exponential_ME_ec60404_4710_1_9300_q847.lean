-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9300_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:29:46.449768+00:00
-- url     : https://prove2.me/submissions/83daf920-6502-478c-a5e9-ca5c98eb3e20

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

private theorem ec60404_4710_1_400 :
    ∀ (y : Real), @LE.le Real Real.instLE ec60404_4710_1_232 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_232 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec60404_4710_1_232

private theorem ec60404_4710_1_408 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s ec60404_4710_1_259 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_412 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec60404_4710_1_259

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

private theorem ec60404_4710_1_539 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 → @LE.le Real Real.instLE ec60404_4710_1_364 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364

private theorem ec60404_4710_1_547 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_593 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s ec60404_4710_1_449 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_617 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_495) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1476) ec60404_4710_1_495

private theorem ec60404_4710_1_632 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_495) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_495 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1476) ec60404_4710_1_495

private theorem ec60404_4710_1_643 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_654 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec60404_4710_1_449 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_658 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_495) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_495 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1476) ec60404_4710_1_495

private theorem ec60404_4710_1_659 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_662 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_495), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 s ec60404_4710_1_495 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1476) ec60404_4710_1_495

private theorem ec60404_4710_1_665 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_495) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1476) ec60404_4710_1_495 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1476) ec60404_4710_1_495

private theorem ec60404_4710_1_691 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_360 R OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hr

private theorem ec60404_4710_1_697 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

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

private theorem ec60404_4710_1_1276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_980) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_980 ec60404_4710_1_232 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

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

private theorem ec60404_4710_1_1550 :
    ∀ (D : Nat) (R : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_1241 D R))) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_1241 D R)) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_709 (ec60404_4710_1_1241 D R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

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

private theorem ec60404_4710_1_1617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_168 ec60404_4710_1_1421 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1635 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1614

private theorem ec60404_4710_1_1672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1614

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

private theorem ec60404_4710_1_1844 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_317 (ec60404_4710_1_1631 D R)

private theorem ec60404_4710_1_1852 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_261 (ec60404_4710_1_1631 D R)

private theorem ec60404_4710_1_1853 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1804 R)

private theorem ec60404_4710_1_1855 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R) ec60404_4710_1_172 (ec60404_4710_1_1631 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_348 (ec60404_4710_1_1631 D R)

private theorem ec60404_4710_1_1858 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1804 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1804 R)

private theorem ec60404_4710_1_1868 :
    ∀ (D : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1847 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1847 D R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.add k l) Bool.true :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1847 D R)

private theorem ec60404_4710_1_1876 :
    ∀ (D : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.mul (Nat.succ n) k) s :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_1847 D R)

private theorem ec60404_4710_1_1880 :
    ∀ (D : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1847 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1847 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_1847 D R)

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

private theorem ec60404_4710_1_1963 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_319 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738

private theorem ec60404_4710_1_1966 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1967 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738

private theorem ec60404_4710_1_1968 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1971 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_259 (ec60404_4710_1_1737 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_1972 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1985 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_319 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738

private theorem ec60404_4710_1_1988 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_259 (ec60404_4710_1_1735 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1989 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (D : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2004 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 ec60404_4710_1_319 ec60404_4710_1_1738 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738

private theorem ec60404_4710_1_2007 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) d t :=
  fun (D : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2010 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1973 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1973 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1973

private theorem ec60404_4710_1_2011 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1973 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1973 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1973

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

private theorem ec60404_4710_1_2047 :
    @LE.le Real Real.instLE ec60404_4710_1_403 ec60404_4710_1_980 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_980 ec60404_4710_1_403 ec60404_4710_1_1276

private theorem ec60404_4710_1_2210 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_495 d) :=
  fun (R : Real) ↦ ec60404_4710_1_632 (ec60404_4710_1_1998 R)

private theorem ec60404_4710_1_2217 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) ec60404_4710_1_495 (ec60404_4710_1_1998 R) :=
  fun (R : Real) ↦ ec60404_4710_1_662 (ec60404_4710_1_1998 R)

private theorem ec60404_4710_1_2218 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_495 d) :=
  fun (R : Real) ↦ ec60404_4710_1_658 (ec60404_4710_1_1998 R)

private theorem ec60404_4710_1_2219 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) d t :=
  fun (R : Real) ↦ ec60404_4710_1_617 (ec60404_4710_1_1998 R)

private theorem ec60404_4710_1_2220 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2209 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2209 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2209 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_2209 R)

private theorem ec60404_4710_1_2229 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2209 R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2209 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_2209 R)

private theorem ec60404_4710_1_2241 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2209 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2209 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_2209 R)

private theorem ec60404_4710_1_2256 :
    ∀ (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2209 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2209 R) (Nat.mul (Nat.succ n) k) s :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_2209 R)

private theorem ec60404_4710_1_2381 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) ec60404_4710_1_1011 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.mul (Nat.succ (nat_lit 1)) ec60404_4710_1_1011) Bool.true :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1876 D R ec60404_4710_1_1011 Bool.true (nat_lit 1)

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

private theorem ec60404_4710_1_2637 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) ec60404_4710_1_1092 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) ec60404_4710_1_708 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.add ec60404_4710_1_1092 ec60404_4710_1_708) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1847 D R) ec60404_4710_1_1092 ec60404_4710_1_708 Bool.true Bool.true

private theorem ec60404_4710_1_2666 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_250 R) :=
  fun (R : Real) ↦ ec60404_4710_1_336 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)

private theorem ec60404_4710_1_2704 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_495 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_658 (ec60404_4710_1_2550 D R)

private theorem ec60404_4710_1_2708 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_495 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_632 (ec60404_4710_1_2550 D R)

private theorem ec60404_4710_1_2709 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_662 (ec60404_4710_1_2550 D R)

private theorem ec60404_4710_1_2715 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) d t :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_617 (ec60404_4710_1_2550 D R)

private theorem ec60404_4710_1_2717 :
    ∀ (D : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2706 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2706 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_2706 D R)

private theorem ec60404_4710_1_2720 :
    ∀ (D : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2706 D R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2706 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_2706 D R)

private theorem ec60404_4710_1_2726 :
    ∀ (D : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2706 D R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2706 D R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2706 D R) (Nat.add k l) (Bool.or s t) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_2706 D R)

private theorem ec60404_4710_1_2735 :
    ∀ (D : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2706 D R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2706 D R) (Nat.mul (Nat.succ n) k) s :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_2706 D R)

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

private theorem ec60404_4710_1_3055 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_494 (ec60404_4710_1_2915 j D R)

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

private theorem ec60404_4710_1_3329 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) ec60404_4710_1_148 (ec60404_4710_1_1279 R) :=
  fun (R : Real) ↦ ec60404_4710_1_1815 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R)

private theorem ec60404_4710_1_3385 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R) ec60404_4710_1_19 ec60404_4710_1_677 :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_322 (ec60404_4710_1_1631 D R) ec60404_4710_1_19 (ec60404_4710_1_1241 D R) ec60404_4710_1_677 (ec60404_4710_1_1855 D R)

private theorem ec60404_4710_1_3411 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_148 (ec60404_4710_1_1250 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)

private theorem ec60404_4710_1_3513 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 ec60404_4710_1_170 ec60404_4710_1_1417 :=
  ec60404_4710_1_1967 ec60404_4710_1_170 ec60404_4710_1_130 ec60404_4710_1_1417 ec60404_4710_1_2004

private theorem ec60404_4710_1_3514 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_148 (ec60404_4710_1_1459 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_2007 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)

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

private theorem ec60404_4710_1_3742 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) ec60404_4710_1_309 (ec60404_4710_1_1606 R) :=
  fun (R : Real) ↦ ec60404_4710_1_2219 R ec60404_4710_1_309 ec60404_4710_1_130 (ec60404_4710_1_1606 R) (ec60404_4710_1_2217 R)

private theorem ec60404_4710_1_3843 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 (nat_lit 1)) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1844 D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) (ec60404_4710_1_3385 D R)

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

private theorem ec60404_4710_1_4006 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 ec60404_4710_1_86 ec60404_4710_1_596 :=
  ec60404_4710_1_1967 ec60404_4710_1_86 ec60404_4710_1_1001 ec60404_4710_1_596 ec60404_4710_1_3513

private theorem ec60404_4710_1_4095 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) ec60404_4710_1_309 (ec60404_4710_1_1700 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2715 D R ec60404_4710_1_309 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1700 D R) (ec60404_4710_1_2709 D R)

private theorem ec60404_4710_1_4193 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) ec60404_4710_1_186 (ec60404_4710_1_1353 R) :=
  fun (R : Real) ↦ ec60404_4710_1_2219 R ec60404_4710_1_186 (ec60404_4710_1_55 R) (ec60404_4710_1_1353 R) (ec60404_4710_1_3742 R)

private theorem ec60404_4710_1_4299 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_1249 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2931 j D R ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2934 j D R)

private theorem ec60404_4710_1_4310 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) ec60404_4710_1_79 (ec60404_4710_1_634 D) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2458 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R)

private theorem ec60404_4710_1_4391 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 ec60404_4710_1_587 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_263 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)

private theorem ec60404_4710_1_4393 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.mul (Nat.succ (nat_lit 37)) ec60404_4710_1_467) Bool.true :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1876 D R ec60404_4710_1_467 Bool.true (nat_lit 37) (ec60404_4710_1_1868 D R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1847 D R)) (ec60404_4710_1_3843 D R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_4404 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_1998 R) ec60404_4710_1_101 ec60404_4710_1_629 :=
  fun (R : Real) ↦ ec60404_4710_1_2219 R ec60404_4710_1_101 (ec60404_4710_1_939 R) ec60404_4710_1_629 (ec60404_4710_1_4193 R)

private theorem ec60404_4710_1_4423 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) ec60404_4710_1_186 (ec60404_4710_1_1047 D) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2715 D R ec60404_4710_1_186 (ec60404_4710_1_939 R) (ec60404_4710_1_1047 D) (ec60404_4710_1_4095 D R)

private theorem ec60404_4710_1_4497 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_221 ec60404_4710_1_1368 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)

private theorem ec60404_4710_1_4532 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec60404_4710_1_495 (ec60404_4710_1_2550 D R) ec60404_4710_1_101 ec60404_4710_1_629 :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2715 D R ec60404_4710_1_101 (ec60404_4710_1_244 D) ec60404_4710_1_629 (ec60404_4710_1_4423 D R)

private theorem ec60404_4710_1_4565 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 (ec60404_4710_1_1631 D R)) ec60404_4710_1_1413 Bool.true → @LT.lt Real Real.instLT ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_1241 D R)) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_299 (ec60404_4710_1_1631 D R) ec60404_4710_1_1413 ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_1241 D R)) ec60404_4710_1_320 ec60404_4710_1_650 (ec60404_4710_1_3843 D R) (ec60404_4710_1_1880 D R (ec60404_4710_1_1241 D R) ec60404_4710_1_479 (nat_lit 2) (ec60404_4710_1_1852 D R ec60404_4710_1_19 (ec60404_4710_1_1241 D R) ec60404_4710_1_677 (ec60404_4710_1_1855 D R))) (nat_lit 99) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_4584 :
    ∀ (D : Nat) (R : Real), @LT.lt Real Real.instLT ec60404_4710_1_375 (ec60404_4710_1_1288 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.add ec60404_4710_1_476 ec60404_4710_1_688) Bool.true :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1868 D R ec60404_4710_1_375 (ec60404_4710_1_1288 D R) ec60404_4710_1_476 ec60404_4710_1_688 (ec60404_4710_1_1880 D R ec60404_4710_1_232 ec60404_4710_1_314 (nat_lit 69) (ec60404_4710_1_1852 D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) (ec60404_4710_1_3385 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_1847 D R) (ec60404_4710_1_1241 D R) ec60404_4710_1_445 (nat_lit 100) (ec60404_4710_1_1844 D R ec60404_4710_1_19 (ec60404_4710_1_1241 D R) ec60404_4710_1_677 (ec60404_4710_1_1855 D R)))

private theorem ec60404_4710_1_4606 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_36 ec60404_4710_1_544 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R)

private theorem ec60404_4710_1_4703 :
    @LT.lt Real Real.instLT ec60404_4710_1_1091 ec60404_4710_1_357 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (Nat.add ec60404_4710_1_570 ec60404_4710_1_429) ec60404_4710_1_1091 ec60404_4710_1_357 (Nat.mul (nat_lit 10) ec60404_4710_1_465) (Nat.mul (nat_lit 7) ec60404_4710_1_347) (ec60404_4710_1_1635 ec60404_4710_1_1001 ec60404_4710_1_465 (nat_lit 10) (ec60404_4710_1_1598 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1672 ec60404_4710_1_232 ec60404_4710_1_347 (nat_lit 7) (ec60404_4710_1_1611 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1614 ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_570 ec60404_4710_1_429 (ec60404_4710_1_1672 ec60404_4710_1_1001 ec60404_4710_1_486 (nat_lit 100) (ec60404_4710_1_1611 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1635 ec60404_4710_1_232 ec60404_4710_1_279 (nat_lit 70) (ec60404_4710_1_1598 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_4710_1_4718 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (Nat.add ec60404_4710_1_696 ec60404_4710_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 (nat_lit 0) (ec60404_4710_1_249 ec60404_4710_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1599) (ec60404_4710_1_1601 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1599 ec60404_4710_1_696 ec60404_4710_1_1016 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1599 ec60404_4710_1_462 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1599 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1599) (ec60404_4710_1_1602 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1599 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_506 ec60404_4710_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1599 ec60404_4710_1_232 ec60404_4710_1_280 (nat_lit 69) (ec60404_4710_1_1601 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1599 ec60404_4710_1_1001 ec60404_4710_1_457 (nat_lit 100) (ec60404_4710_1_1602 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_4710_1_4731 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 ec60404_4710_1_130 ec60404_4710_1_4718 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_130 ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec60404_4710_1_4784 :
    @LT.lt Real Real.instLT ec60404_4710_1_375 ec60404_4710_1_248 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec60404_4710_1_319 ec60404_4710_1_1738 (Nat.add ec60404_4710_1_1116 ec60404_4710_1_1201) ec60404_4710_1_375 ec60404_4710_1_248 (Nat.mul (nat_lit 69) ec60404_4710_1_451) (Nat.mul (nat_lit 100) ec60404_4710_1_788) (ec60404_4710_1_2010 ec60404_4710_1_232 ec60404_4710_1_451 (nat_lit 69) (ec60404_4710_1_1985 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec60404_4710_1_4006)) (ec60404_4710_1_2011 ec60404_4710_1_130 ec60404_4710_1_788 (nat_lit 100) (ec60404_4710_1_1963 ec60404_4710_1_170 ec60404_4710_1_130 ec60404_4710_1_1417 ec60404_4710_1_2004)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1973 ec60404_4710_1_1116 ec60404_4710_1_1201 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1973 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_562 ec60404_4710_1_753 (ec60404_4710_1_2011 ec60404_4710_1_232 ec60404_4710_1_507 (nat_lit 69) (ec60404_4710_1_1963 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec60404_4710_1_4006)) (ec60404_4710_1_2010 ec60404_4710_1_1001 ec60404_4710_1_679 (nat_lit 100) (ec60404_4710_1_1985 ec60404_4710_1_86 ec60404_4710_1_1001 ec60404_4710_1_596 ec60404_4710_1_3513)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1973 ec60404_4710_1_1133 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_4710_1_1973 ec60404_4710_1_1001 ec60404_4710_1_130 ec60404_4710_1_558 ec60404_4710_1_768 (ec60404_4710_1_1963 ec60404_4710_1_86 ec60404_4710_1_1001 ec60404_4710_1_596 ec60404_4710_1_3513) (ec60404_4710_1_1985 ec60404_4710_1_170 ec60404_4710_1_130 ec60404_4710_1_1417 ec60404_4710_1_2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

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

private theorem ec60404_4710_1_4834 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) (Nat.add ec60404_4710_1_566 ec60404_4710_1_1777) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2463 D R ec60404_4710_1_566 ec60404_4710_1_1777 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2423 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2465 D R) (ec60404_4710_1_2433 D R (nat_lit 1) (ec60404_4710_1_244 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4310 D R)) (ec60404_4710_1_4790 D hd)) (ec60404_4710_1_2463 D R ec60404_4710_1_734 ec60404_4710_1_1390 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2423 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_2465 D R) (ec60404_4710_1_2433 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R)) (ec60404_4710_1_422 (ec60404_4710_1_1549 R) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1804 R)) (ec60404_4710_1_1823 R (nat_lit 1) (ec60404_4710_1_939 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3903 R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1853 R ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1804 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1858 R) (ec60404_4710_1_1822 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)) (ec60404_4710_1_1404 R hr)) (ec60404_4710_1_1853 R ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1804 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1858 R) (ec60404_4710_1_1822 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R)) ec60404_4710_1_4731) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1804 R) (ec60404_4710_1_376 R) (ec60404_4710_1_939 R) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1804 R) (ec60404_4710_1_55 R) ec60404_4710_1_130 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1823 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)) (ec60404_4710_1_1823 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R))) (ec60404_4710_1_1822 R (nat_lit 1) (ec60404_4710_1_939 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3903 R)) (ec60404_4710_1_1843 R hr)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_2423 D R) (ec60404_4710_1_1107 D R) (ec60404_4710_1_1241 D R) ec60404_4710_1_1033 ec60404_4710_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_2423 D R) (ec60404_4710_1_244 D) (ec60404_4710_1_939 R) ec60404_4710_1_500 ec60404_4710_1_619 (ec60404_4710_1_2448 D R (nat_lit 1) (ec60404_4710_1_244 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4310 D R)) (ec60404_4710_1_2448 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R))) (ec60404_4710_1_2433 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)) (ec60404_4710_1_4806 D hd R hr)))

private theorem ec60404_4710_1_4835 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_422 (ec60404_4710_1_2262 D R) ec60404_4710_1_2090 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) (nat_lit 0) ec60404_4710_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_2423 D R)) (ec60404_4710_1_2448 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_4834 D hd R hr)

private theorem ec60404_4710_1_4839 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2706 D R) (Nat.add ec60404_4710_1_1285 ec60404_4710_1_1791) (Bool.or Bool.true Bool.false) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2726 D R ec60404_4710_1_1285 ec60404_4710_1_1791 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2706 D R) ec60404_4710_1_375 (ec60404_4710_1_996 R) ec60404_4710_1_796 ec60404_4710_1_928 (ec60404_4710_1_2717 D R ec60404_4710_1_232 ec60404_4710_1_589 (nat_lit 69) (ec60404_4710_1_2704 D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec60404_4710_1_4532 D R))) (ec60404_4710_1_2720 D R (ec60404_4710_1_939 R) ec60404_4710_1_854 (nat_lit 100) (ec60404_4710_1_2708 D R ec60404_4710_1_186 (ec60404_4710_1_939 R) (ec60404_4710_1_1047 D) (ec60404_4710_1_4095 D R))) (ec60404_4710_1_665 (ec60404_4710_1_1998 R) ec60404_4710_1_2832 ec60404_4710_1_375 (ec60404_4710_1_996 R) ec60404_4710_1_733 ec60404_4710_1_868 (ec60404_4710_1_2229 R ec60404_4710_1_232 ec60404_4710_1_614 (nat_lit 69) (ec60404_4710_1_2210 R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec60404_4710_1_4404 R))) (ec60404_4710_1_2241 R (ec60404_4710_1_939 R) ec60404_4710_1_770 (nat_lit 100) (ec60404_4710_1_2218 R ec60404_4710_1_101 (ec60404_4710_1_939 R) ec60404_4710_1_629 (ec60404_4710_1_4193 R))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2220 R ec60404_4710_1_993 ec60404_4710_1_2537 Bool.false Bool.true (ec60404_4710_1_2256 R ec60404_4710_1_891 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2209 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) (nat_lit 0) ec60404_4710_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_2209 R)) (ec60404_4710_1_2210 R ec60404_4710_1_186 (ec60404_4710_1_55 R) (ec60404_4710_1_1353 R) (ec60404_4710_1_3742 R)) (ec60404_4710_1_1404 R hr))) (ec60404_4710_1_2220 R ec60404_4710_1_1336 ec60404_4710_1_1790 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2209 R) ec60404_4710_1_375 ec60404_4710_1_248 ec60404_4710_1_796 ec60404_4710_1_953 (ec60404_4710_1_2241 R ec60404_4710_1_232 ec60404_4710_1_589 (nat_lit 69) (ec60404_4710_1_2218 R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec60404_4710_1_4404 R))) (ec60404_4710_1_2229 R ec60404_4710_1_130 ec60404_4710_1_910 (nat_lit 100) (ec60404_4710_1_2210 R ec60404_4710_1_309 ec60404_4710_1_130 (ec60404_4710_1_1606 R) (ec60404_4710_1_2217 R))) ec60404_4710_1_4784) (ec60404_4710_1_2256 R ec60404_4710_1_1703 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_2209 R) (ec60404_4710_1_376 R) (ec60404_4710_1_939 R) ec60404_4710_1_1313 ec60404_4710_1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_2209 R) (ec60404_4710_1_55 R) ec60404_4710_1_130 ec60404_4710_1_867 ec60404_4710_1_901 (ec60404_4710_1_2218 R ec60404_4710_1_186 (ec60404_4710_1_55 R) (ec60404_4710_1_1353 R) (ec60404_4710_1_3742 R)) (ec60404_4710_1_2218 R ec60404_4710_1_309 ec60404_4710_1_130 (ec60404_4710_1_1606 R) (ec60404_4710_1_2217 R))) (ec60404_4710_1_2210 R ec60404_4710_1_101 (ec60404_4710_1_939 R) ec60404_4710_1_629 (ec60404_4710_1_4193 R)) (ec60404_4710_1_1843 R hr))))))) (ec60404_4710_1_2735 D R ec60404_4710_1_1701 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_2706 D R) (ec60404_4710_1_1107 D R) (ec60404_4710_1_1241 D R) ec60404_4710_1_1217 ec60404_4710_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_2706 D R) (ec60404_4710_1_244 D) (ec60404_4710_1_939 R) ec60404_4710_1_770 ec60404_4710_1_867 (ec60404_4710_1_2704 D R ec60404_4710_1_101 (ec60404_4710_1_244 D) ec60404_4710_1_629 (ec60404_4710_1_4423 D R)) (ec60404_4710_1_2704 D R ec60404_4710_1_186 (ec60404_4710_1_939 R) (ec60404_4710_1_1047 D) (ec60404_4710_1_4095 D R))) (ec60404_4710_1_2708 D R ec60404_4710_1_309 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1700 D R) (ec60404_4710_1_2709 D R)) (ec60404_4710_1_4806 D hd R hr)))

private theorem ec60404_4710_1_4843 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2706 D R) (Nat.add ec60404_4710_1_938 ec60404_4710_1_2507) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2726 D R ec60404_4710_1_938 ec60404_4710_1_2507 Bool.false Bool.true (ec60404_4710_1_2735 D R ec60404_4710_1_834 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2706 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) (nat_lit 0) ec60404_4710_1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_2706 D R)) (ec60404_4710_1_2708 D R ec60404_4710_1_101 (ec60404_4710_1_244 D) ec60404_4710_1_629 (ec60404_4710_1_4423 D R)) (ec60404_4710_1_4790 D hd))) (ec60404_4710_1_4839 D hd R hr)

private theorem ec60404_4710_1_4844 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT ec60404_4710_1_375 (ec60404_4710_1_1288 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_665 (ec60404_4710_1_2550 D R) ec60404_4710_1_2790 ec60404_4710_1_375 (ec60404_4710_1_1288 D R) ec60404_4710_1_733 ec60404_4710_1_967 (ec60404_4710_1_2720 D R ec60404_4710_1_232 ec60404_4710_1_614 (nat_lit 69) (ec60404_4710_1_2708 D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec60404_4710_1_4532 D R))) (ec60404_4710_1_2717 D R (ec60404_4710_1_1241 D R) ec60404_4710_1_901 (nat_lit 100) (ec60404_4710_1_2704 D R ec60404_4710_1_309 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1700 D R) (ec60404_4710_1_2709 D R))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_4843 D hd R hr)

private theorem ec60404_4710_1_4846 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.add ec60404_4710_1_476 ec60404_4710_1_688) Bool.true :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_4584 D R (ec60404_4710_1_4844 D hd R hr)

private theorem ec60404_4710_1_4848 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.mul (Nat.succ (nat_lit 1)) ec60404_4710_1_1011) Bool.true :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2381 D R (ec60404_4710_1_4846 D hd R hr)

private theorem ec60404_4710_1_4850 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) ec60404_4710_1_708 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.add ec60404_4710_1_1092 ec60404_4710_1_708) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2637 D R (ec60404_4710_1_4848 D hd R hr)

private theorem ec60404_4710_1_4852 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1847 D R) (Nat.add ec60404_4710_1_1092 ec60404_4710_1_708) (Bool.or Bool.true Bool.true) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_4850 D hd R hr (ec60404_4710_1_4393 D R)

private theorem ec60404_4710_1_4854 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_1241 D R)) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_4565 D R (ec60404_4710_1_4852 D hd R hr)

private theorem ec60404_4710_1_4856 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_1241 D R)) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_1550 D R (ec60404_4710_1_4854 D hd R hr)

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

private theorem ec60404_4710_1_4933 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4895 j D R z genericMarker).1

private theorem ec60404_4710_1_4939 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_1241 D R)) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_4856 D hd R hr

private theorem ec60404_4710_1_4970 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False) → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_4948 z) ec60404_4710_1_384

private theorem ec60404_4710_1_4971 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_4710_1_232) :=
  fun (z : Nat) ↦ ec60404_4710_1_227 (ec60404_4710_1_4948 z) ec60404_4710_1_232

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

private theorem ec60404_4710_1_5057 :
    ∀ (z : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → @LE.le Real Real.instLE (ec60404_4710_1_4980 z) ec60404_4710_1_1303) → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384) (ec60404_4710_1_4980 z) ec60404_4710_1_1303

private theorem ec60404_4710_1_5061 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1189 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_4710_1_1189) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5042 z ec60404_4710_1_1189 Bool.true (nat_lit 9)

private theorem ec60404_4710_1_5073 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1252 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_937 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_1252 ec60404_4710_1_937) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_4710_1_5045 z ec60404_4710_1_1252 ec60404_4710_1_937 Bool.true Bool.true

private theorem ec60404_4710_1_5091 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ @id (ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z)) (@ec60404_4710_1_178 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R) z (ec60404_4710_1_4933 j D R z genericMarker).2)

private theorem ec60404_4710_1_5108 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 2) (ec60404_4710_1_111 z) (ec60404_4710_1_5091 j D R z genericMarker)

private theorem ec60404_4710_1_5122 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 1) (ec60404_4710_1_4928 z) (ec60404_4710_1_5108 j D R z genericMarker)

private theorem ec60404_4710_1_5125 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_298 (ec60404_4710_1_5026 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z)

private theorem ec60404_4710_1_5136 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4980 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 0) (ec60404_4710_1_4980 z) (ec60404_4710_1_4929 j D R (nat_lit 0) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5139 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4912 j D R (ec60404_4710_1_4948 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_4904 j D R (nat_lit 1) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5143 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_188 (ec60404_4710_1_5020 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)

private theorem ec60404_4710_1_5150 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_117 (ec60404_4710_1_5003 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

private theorem ec60404_4710_1_5151 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 ec60404_4710_1_117) :=
  fun (z : Nat) ↦ ec60404_4710_1_5032 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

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

private theorem ec60404_4710_1_5168 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4970 z (ec60404_4710_1_5057 z (ec60404_4710_1_4971 z (ec60404_4710_1_5139 j D R z genericMarker)) (ec60404_4710_1_5164 z (ec60404_4710_1_5165 z (ec60404_4710_1_5073 z (ec60404_4710_1_5061 z (ec60404_4710_1_5163 z (ec60404_4710_1_4909 j D R (ec60404_4710_1_4980 z) (ec60404_4710_1_4927 j D R) (ec60404_4710_1_5136 j D R z genericMarker)))) (ec60404_4710_1_5158 z)))))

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

private theorem ec60404_4710_1_5252 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5279 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_1241 D R)) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_4939 D hd R hr

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5326 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5168 j D R z genericMarker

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

private theorem ec60404_4710_1_5509 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j m : Nat) ↦ (ec60404_4710_1_5356 j m).2.2.2.2.2.2.2.2.2.2.1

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

private theorem ec60404_4710_1_5696 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5717 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5719 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) d t :=
  fun (j m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5723 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5725 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5706 j m)

private theorem ec60404_4710_1_5729 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5715 j m)

private theorem ec60404_4710_1_5734 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5715 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5715 j m)

private theorem ec60404_4710_1_5742 :
    ∀ (j m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5715 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5715 j m) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5715 j m) (Nat.add k l) Bool.false :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5715 j m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec60404_4710_1_5853 :
    ∀ (j m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) (ec60404_4710_1_5696 j m)

private theorem ec60404_4710_1_5867 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_148 (ec60404_4710_1_5503 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)

private theorem ec60404_4710_1_6003 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_79 (ec60404_4710_1_5373 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)

private theorem ec60404_4710_1_6021 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) ec60404_4710_1_148 (ec60404_4710_1_5572 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5719 j m ec60404_4710_1_148 (ec60404_4710_1_5347 m) (ec60404_4710_1_5572 j m) (ec60404_4710_1_5725 j m)

private theorem ec60404_4710_1_6159 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5706 j m) ec60404_4710_1_79 (ec60404_4710_1_5495 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5719 j m ec60404_4710_1_79 (ec60404_4710_1_940 j) (ec60404_4710_1_5495 j m) (ec60404_4710_1_6021 j m)

private theorem ec60404_4710_1_6653 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6654 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6655 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6657 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6658 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6660 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6661 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6663 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6664 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6665 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6666 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6667 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6669 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_1001 ec60404_4710_1_2667 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_2667) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6658 j D R z m tiny ec60404_4710_1_1001 ec60404_4710_1_2667

private theorem ec60404_4710_1_6670 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_232 ec60404_4710_1_2564 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_2564) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6658 j D R z m tiny ec60404_4710_1_232 ec60404_4710_1_2564

private theorem ec60404_4710_1_6672 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5426 j m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6660 j D R z m tiny (ec60404_4710_1_5426 j m)

private theorem ec60404_4710_1_6686 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_422 (ec60404_4710_1_5520 m) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5544 m)) (ec60404_4710_1_5568 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5581 m ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5218 m)) (ec60404_4710_1_5581 m ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)) ec60404_4710_1_1954) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5544 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5544 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_5568 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5568 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m))) (ec60404_4710_1_5550 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (ec60404_4710_1_5236 m))))

private theorem ec60404_4710_1_6687 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5466 j hj m (ec60404_4710_1_6686 m)

private theorem ec60404_4710_1_6691 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5509 j m (ec60404_4710_1_6687 j hj m)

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

private theorem ec60404_4710_1_6760 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2477 (ec60404_4710_1_6647 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2477 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6647 j D R z m tiny) (ec60404_4710_1_6653 j D R z m tiny)

private theorem ec60404_4710_1_6817 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5426 j m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) (ec60404_4710_1_412 (ec60404_4710_1_5706 j m) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5715 j m)) (ec60404_4710_1_5723 j m (nat_lit 1) (ec60404_4710_1_5416 j m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6159 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec60404_4710_1_5729 j m ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.false (ec60404_4710_1_5742 j m (ec60404_4710_1_940 j) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5734 j m) (ec60404_4710_1_5717 j m ec60404_4710_1_79 (ec60404_4710_1_940 j) (ec60404_4710_1_5495 j m) (ec60404_4710_1_6021 j m)) (ec60404_4710_1_539 (ec60404_4710_1_940 j) ec60404_4710_1_697 (ec60404_4710_1_400 (ec60404_4710_1_880 j) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_730 j)).2 (ec60404_4710_1_5191 j hj)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec60404_4710_1_5729 j m ec60404_4710_1_855 ec60404_4710_1_1363 Bool.false Bool.false (ec60404_4710_1_5742 j m (ec60404_4710_1_5347 m) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5734 j m) (ec60404_4710_1_5717 j m ec60404_4710_1_148 (ec60404_4710_1_5347 m) (ec60404_4710_1_5572 j m) (ec60404_4710_1_5725 j m)) (ec60404_4710_1_539 (ec60404_4710_1_5347 m) ec60404_4710_1_697 (ec60404_4710_1_400 (ec60404_4710_1_5284 m) ((ec60404_4710_1_5252 m).2 (ec60404_4710_1_6686 m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5715 j m) (ec60404_4710_1_5430 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5715 j m) (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_5723 j m ec60404_4710_1_79 (ec60404_4710_1_940 j) (ec60404_4710_1_5495 j m) (ec60404_4710_1_6021 j m)) (ec60404_4710_1_5723 j m ec60404_4710_1_148 (ec60404_4710_1_5347 m) (ec60404_4710_1_5572 j m) (ec60404_4710_1_5725 j m))) (ec60404_4710_1_5717 j m (nat_lit 1) (ec60404_4710_1_5416 j m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6159 j m)) (ec60404_4710_1_6691 j hj m))))) (ec60404_4710_1_5853 j m))

private theorem ec60404_4710_1_6823 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2437 (ec60404_4710_1_6624 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2437 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6624 j D R z m tiny) (ec60404_4710_1_6760 j D R z m tiny)

private theorem ec60404_4710_1_6880 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2393 (ec60404_4710_1_6598 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2393 (ec60404_4710_1_5502 m) (ec60404_4710_1_6598 j D R z m tiny) (ec60404_4710_1_6823 j D R z m tiny)

private theorem ec60404_4710_1_6928 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2374 (ec60404_4710_1_6596 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2374 (ec60404_4710_1_5395 m) (ec60404_4710_1_6596 j D R z m tiny) (ec60404_4710_1_6880 j D R z m tiny)

private theorem ec60404_4710_1_6976 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2338 (ec60404_4710_1_6593 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2338 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6593 j D R z m tiny) (ec60404_4710_1_6928 j D R z m tiny)

private theorem ec60404_4710_1_6977 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5478 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_2338) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2338 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6593 j D R z m tiny) (ec60404_4710_1_6928 j D R z m tiny)

private theorem ec60404_4710_1_7001 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2291 (ec60404_4710_1_6566 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2291 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6566 j D R z m tiny) (ec60404_4710_1_6976 j D R z m tiny)

private theorem ec60404_4710_1_7015 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2259 (ec60404_4710_1_6543 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2259 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6543 j D R z m tiny) (ec60404_4710_1_7001 j D R z m tiny)

private theorem ec60404_4710_1_7028 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2193 (ec60404_4710_1_6538 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2193 (ec60404_4710_1_5328 m) (ec60404_4710_1_6538 j D R z m tiny) (ec60404_4710_1_7015 j D R z m tiny)

private theorem ec60404_4710_1_7048 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2168 (ec60404_4710_1_6529 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2168 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6529 j D R z m tiny) (ec60404_4710_1_7028 j D R z m tiny)

private theorem ec60404_4710_1_7056 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2131 (ec60404_4710_1_6521 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2131 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6521 j D R z m tiny) (ec60404_4710_1_7048 j D R z m tiny)

private theorem ec60404_4710_1_7078 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2093 (ec60404_4710_1_6516 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2093 (ec60404_4710_1_5361 m) (ec60404_4710_1_6516 j D R z m tiny) (ec60404_4710_1_7056 j D R z m tiny)

private theorem ec60404_4710_1_7161 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2030 (ec60404_4710_1_6513 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2030 (ec60404_4710_1_4958 z) (ec60404_4710_1_6513 j D R z m tiny) (ec60404_4710_1_7078 j D R z m tiny)

private theorem ec60404_4710_1_7243 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1978 (ec60404_4710_1_6507 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1978 (ec60404_4710_1_5290 m) (ec60404_4710_1_6507 j D R z m tiny) (ec60404_4710_1_7161 j D R z m tiny)

private theorem ec60404_4710_1_7303 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1920 (ec60404_4710_1_6506 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1920 (ec60404_4710_1_4896 z) (ec60404_4710_1_6506 j D R z m tiny) (ec60404_4710_1_7243 j D R z m tiny)

private theorem ec60404_4710_1_7358 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1861 (ec60404_4710_1_6497 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1861 (ec60404_4710_1_5463 z m) (ec60404_4710_1_6497 j D R z m tiny) (ec60404_4710_1_7303 j D R z m tiny)

private theorem ec60404_4710_1_7427 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1828 (ec60404_4710_1_6485 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1828 (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_6485 j D R z m tiny) (ec60404_4710_1_7358 j D R z m tiny)

private theorem ec60404_4710_1_7470 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5426 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1755) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1755 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6481 j D R z m tiny) (ec60404_4710_1_7427 j D R z m tiny)

private theorem ec60404_4710_1_7471 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1755 (ec60404_4710_1_6481 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1755 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6481 j D R z m tiny) (ec60404_4710_1_7427 j D R z m tiny)

private theorem ec60404_4710_1_7472 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5426 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_1755) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_1755 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6481 j D R z m tiny) (ec60404_4710_1_7427 j D R z m tiny)

private theorem ec60404_4710_1_7503 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_379 ec60404_4710_1_2584 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3246 ec60404_4710_1_2584) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6672 j D R z m tiny ec60404_4710_1_379 ec60404_4710_1_3246 ec60404_4710_1_2584 (ec60404_4710_1_7470 j D R z m tiny)

private theorem ec60404_4710_1_7504 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5204 D R)) ec60404_4710_1_2624 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R))) (Nat.add ec60404_4710_1_3241 ec60404_4710_1_2624) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6665 j D R z m tiny (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R) ec60404_4710_1_3241 ec60404_4710_1_2624 (ec60404_4710_1_7472 j D R z m tiny)

private theorem ec60404_4710_1_7523 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1686 (ec60404_4710_1_6472 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1686 (ec60404_4710_1_5360 m) (ec60404_4710_1_6472 j D R z m tiny) (ec60404_4710_1_7471 j D R z m tiny)

private theorem ec60404_4710_1_7587 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1663 (ec60404_4710_1_6428 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1663 (ec60404_4710_1_5461 m) (ec60404_4710_1_6428 j D R z m tiny) (ec60404_4710_1_7523 j D R z m tiny)

private theorem ec60404_4710_1_7632 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1597 (ec60404_4710_1_6422 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1597 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6422 j D R z m tiny) (ec60404_4710_1_7587 j D R z m tiny)

private theorem ec60404_4710_1_7675 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1512 (ec60404_4710_1_6391 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1512 (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_6391 j D R z m tiny) (ec60404_4710_1_7632 j D R z m tiny)

private theorem ec60404_4710_1_7712 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1467 (ec60404_4710_1_6342 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1467 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6342 j D R z m tiny) (ec60404_4710_1_7675 j D R z m tiny)

private theorem ec60404_4710_1_7751 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1449 (ec60404_4710_1_6233 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1449 (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_6233 j D R z m) (ec60404_4710_1_7712 j D R z m tiny)

private theorem ec60404_4710_1_7801 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1391 (ec60404_4710_1_6205 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1391 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6205 j D R z m) (ec60404_4710_1_7751 j D R z m tiny)

private theorem ec60404_4710_1_7841 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1334 (ec60404_4710_1_6139 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1334 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6139 j D R z m) (ec60404_4710_1_7801 j D R z m tiny)

private theorem ec60404_4710_1_7884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1282 (ec60404_4710_1_6083 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1282 (ec60404_4710_1_5382 m) (ec60404_4710_1_6083 j D R z m) (ec60404_4710_1_7841 j D R z m tiny)

private theorem ec60404_4710_1_7932 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1235 (ec60404_4710_1_6056 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1235 (ec60404_4710_1_5321 m) (ec60404_4710_1_6056 j D R z m) (ec60404_4710_1_7884 j D R z m tiny)

private theorem ec60404_4710_1_7968 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1166 (ec60404_4710_1_6035 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1166 (ec60404_4710_1_5231 m) (ec60404_4710_1_6035 j D R z m) (ec60404_4710_1_7932 j D R z m tiny)

private theorem ec60404_4710_1_8003 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1119 (ec60404_4710_1_6007 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1119 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6007 j D R z m) (ec60404_4710_1_7968 j D R z m tiny)

private theorem ec60404_4710_1_8052 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1089 (ec60404_4710_1_5979 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1089 (ec60404_4710_1_4948 z) (ec60404_4710_1_5979 j D R z m) (ec60404_4710_1_8003 j D R z m tiny)

private theorem ec60404_4710_1_8053 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_4948 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1089) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1089 (ec60404_4710_1_4948 z) (ec60404_4710_1_5979 j D R z m) (ec60404_4710_1_8003 j D R z m tiny)

private theorem ec60404_4710_1_8095 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1030 (ec60404_4710_1_5960 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1030 (ec60404_4710_1_4928 z) (ec60404_4710_1_5960 j D R z m) (ec60404_4710_1_8052 j D R z m tiny)

private theorem ec60404_4710_1_8152 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_966 (ec60404_4710_1_5936 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_966 (ec60404_4710_1_111 z) (ec60404_4710_1_5936 j D R z m) (ec60404_4710_1_8095 j D R z m tiny)

private theorem ec60404_4710_1_8191 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_913 (ec60404_4710_1_5868 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_913 (ec60404_4710_1_5387 z m) (ec60404_4710_1_5868 j D R m) (ec60404_4710_1_8152 j D R z m tiny)

private theorem ec60404_4710_1_8226 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_828 (ec60404_4710_1_5839 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_828 ec60404_4710_1_135 (ec60404_4710_1_5839 j D R m) (ec60404_4710_1_8191 j D R z m tiny)

private theorem ec60404_4710_1_8263 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_771 (ec60404_4710_1_5784 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_771 (ec60404_4710_1_5232 m) (ec60404_4710_1_5784 j D R m) (ec60404_4710_1_8226 j D R z m tiny)

private theorem ec60404_4710_1_8286 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_568 (ec60404_4710_1_5745 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_568 ec60404_4710_1_130 (ec60404_4710_1_5745 j D R m) (ec60404_4710_1_8263 j D R z m tiny)

private theorem ec60404_4710_1_8299 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_442 (ec60404_4710_1_5713 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_442 ec60404_4710_1_1001 (ec60404_4710_1_5713 j D R m) (ec60404_4710_1_8286 j D R z m tiny)

private theorem ec60404_4710_1_8301 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_442) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_442 ec60404_4710_1_1001 (ec60404_4710_1_5713 j D R m) (ec60404_4710_1_8286 j D R z m tiny)

private theorem ec60404_4710_1_8326 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_4710_1_1001) (Nat.mul (nat_lit 1) ec60404_4710_1_2667) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6669 j D R z m tiny (nat_lit 1) (ec60404_4710_1_8301 j D R z m tiny)

private theorem ec60404_4710_1_8329 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_305 (ec60404_4710_1_5626 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_305 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5626 j D R m) (ec60404_4710_1_8299 j D R z m tiny)

private theorem ec60404_4710_1_8330 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5204 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_305) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_305 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5626 j D R m) (ec60404_4710_1_8299 j D R z m tiny)

private theorem ec60404_4710_1_8331 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5204 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_305) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_305 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5626 j D R m) (ec60404_4710_1_8299 j D R z m tiny)

private theorem ec60404_4710_1_8355 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_1086 ec60404_4710_1_2672 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5204 D R) ec60404_4710_1_1086) (Nat.add ec60404_4710_1_2636 ec60404_4710_1_2672) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6660 j D R z m tiny (ec60404_4710_1_5204 D R) ec60404_4710_1_1086 ec60404_4710_1_2636 ec60404_4710_1_2672 (ec60404_4710_1_8331 j D R z m tiny)

private theorem ec60404_4710_1_8356 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_151 ec60404_4710_1_1095 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_151 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1095 (ec60404_4710_1_8329 j D R z m tiny)

private theorem ec60404_4710_1_8357 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5528 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_151) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_151 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1095 (ec60404_4710_1_8329 j D R z m tiny)

private theorem ec60404_4710_1_8358 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5528 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_151) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_151 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1095 (ec60404_4710_1_8329 j D R z m tiny)

private theorem ec60404_4710_1_8377 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_8 ec60404_4710_1_576 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_8 ec60404_4710_1_364 ec60404_4710_1_576 (ec60404_4710_1_8356 j D R z m tiny)

private theorem ec60404_4710_1_8378 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_8) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_8 ec60404_4710_1_364 ec60404_4710_1_576 (ec60404_4710_1_8356 j D R z m tiny)

private theorem ec60404_4710_1_8383 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_5528 j D R m))) (Nat.mul (nat_lit 65536) ec60404_4710_1_2606) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6667 j D R z m tiny (ec60404_4710_1_5528 j D R m) ec60404_4710_1_2606 (nat_lit 65536) (ec60404_4710_1_8358 j D R z m tiny)

private theorem ec60404_4710_1_8398 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1569273039322387588093571004596561740600893594530111238974600)) (ec60404_4710_1_8377 j D R z m tiny)

private theorem ec60404_4710_1_8399 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1569273039322387588093571004596561740600893594530111238974600)) (ec60404_4710_1_8377 j D R z m tiny)

private theorem ec60404_4710_1_8400 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5211 D R) ec60404_4710_1_3721 → @LT.lt Real Real.instLT ec60404_4710_1_364 (ec60404_4710_1_5211 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2593 ec60404_4710_1_3721) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny ec60404_4710_1_364 (ec60404_4710_1_5211 D R) ec60404_4710_1_2593 ec60404_4710_1_3721 (ec60404_4710_1_8378 j D R z m tiny)

private theorem ec60404_4710_1_8401 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5533 j D R m) ec60404_4710_1_3979 → @LT.lt Real Real.instLT (ec60404_4710_1_5596 j D R m) (ec60404_4710_1_5533 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2639 ec60404_4710_1_3979) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny (ec60404_4710_1_5596 j D R m) (ec60404_4710_1_5533 j D R m) ec60404_4710_1_2639 ec60404_4710_1_3979 (ec60404_4710_1_8383 j D R z m tiny)

private theorem ec60404_4710_1_8417 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec60404_4710_1_232)) (Nat.mul (nat_lit 18446744073709551616) ec60404_4710_1_2542) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6667 j D R z m tiny ec60404_4710_1_232 ec60404_4710_1_2542 (nat_lit 18446744073709551616) (ec60404_4710_1_8398 j D R z m tiny)

private theorem ec60404_4710_1_8419 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2564) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6670 j D R z m tiny (nat_lit 1048576) (ec60404_4710_1_8399 j D R z m tiny)

private theorem ec60404_4710_1_8440 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_4948 z) ec60404_4710_1_2854 → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2574 ec60404_4710_1_2854) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_2574 ec60404_4710_1_2854 (ec60404_4710_1_8417 j D R z m tiny)

private theorem ec60404_4710_1_8584 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5478 j D R m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3484 ec60404_4710_1_2584) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6660 j D R z m tiny (ec60404_4710_1_5478 j D R m) ec60404_4710_1_379 ec60404_4710_1_3484 ec60404_4710_1_2584 (ec60404_4710_1_6977 j D R z m tiny) (ec60404_4710_1_8419 j D R z m tiny)

private theorem ec60404_4710_1_8733 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R))) (Nat.add ec60404_4710_1_3241 ec60404_4710_1_2624) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7504 j D R z m tiny (ec60404_4710_1_8330 j D R z m tiny)

private theorem ec60404_4710_1_8747 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5528 j D R m) ec60404_4710_1_2601 → @Eq Real (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3915 ec60404_4710_1_2601) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6664 j D R z m tiny (ec60404_4710_1_5527 j D R m) (ec60404_4710_1_5528 j D R m) ec60404_4710_1_3915 ec60404_4710_1_2601 (ec60404_4710_1_8733 j D R z m tiny)

private theorem ec60404_4710_1_8786 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) ec60404_4710_1_379) (Nat.add ec60404_4710_1_3246 ec60404_4710_1_2584) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7503 j D R z m tiny (ec60404_4710_1_8419 j D R z m tiny)

private theorem ec60404_4710_1_8837 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5532 j m) (ec60404_4710_1_5471 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3593 ec60404_4710_1_3901) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny (ec60404_4710_1_5532 j m) (ec60404_4710_1_5471 j m) ec60404_4710_1_3593 ec60404_4710_1_3901 (ec60404_4710_1_6667 j D R z m tiny (ec60404_4710_1_5481 j m) ec60404_4710_1_3577 (nat_lit 65536) (ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_2477 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6647 j D R z m tiny) (ec60404_4710_1_6653 j D R z m tiny))) (ec60404_4710_1_8786 j D R z m tiny)

private theorem ec60404_4710_1_8868 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3593 ec60404_4710_1_3901) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8837 j D R z m tiny (ec60404_4710_1_6817 j hj m)

private theorem ec60404_4710_1_8874 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 65535899)) ec60404_4710_1_4384) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4384 Bool.true (nat_lit 65535899) (ec60404_4710_1_8868 j D hj R z m tiny)

private theorem ec60404_4710_1_8879 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4500 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4388 ec60404_4710_1_4500) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4388 ec60404_4710_1_4500 Bool.true Bool.true (ec60404_4710_1_8874 j D hj R z m tiny)

private theorem ec60404_4710_1_8897 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2574 ec60404_4710_1_2854) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8440 j D R z m tiny (ec60404_4710_1_8053 j D R z m tiny)

private theorem ec60404_4710_1_8898 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2574 ec60404_4710_1_2854) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_8897 j D R z m tiny (ec60404_4710_1_5326 j D R z genericMarker)

private theorem ec60404_4710_1_8901 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 21267615480703288123800338054413654425599)) ec60404_4710_1_3769) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3769 Bool.true (nat_lit 21267615480703288123800338054413654425599) (ec60404_4710_1_8898 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_8910 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4108 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3798 ec60404_4710_1_4108) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_3798 ec60404_4710_1_4108 Bool.true Bool.true (ec60404_4710_1_8901 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_8919 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5204 D R) ec60404_4710_1_1086) (Nat.add ec60404_4710_1_2636 ec60404_4710_1_2672) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8355 j D R z m tiny (ec60404_4710_1_8326 j D R z m tiny)

private theorem ec60404_4710_1_9011 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5596 j D R m) (ec60404_4710_1_5533 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2639 ec60404_4710_1_3979) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8401 j D R z m tiny (ec60404_4710_1_8584 j D R z m tiny)

private theorem ec60404_4710_1_9015 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2639 ec60404_4710_1_3979) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9011 j D R z m tiny (ec60404_4710_1_6701 j D hj hd R hr m)

private theorem ec60404_4710_1_9019 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 999)) ec60404_4710_1_4311) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4311 Bool.true (nat_lit 999) (ec60404_4710_1_9015 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_9059 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3915 ec60404_4710_1_2601) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8747 j D R z m tiny (ec60404_4710_1_8357 j D R z m tiny)

private theorem ec60404_4710_1_9065 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3915 ec60404_4710_1_2601) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9059 j D R z m tiny (ec60404_4710_1_6699 j D hj hd R hr m)

private theorem ec60404_4710_1_9067 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 65535999)) ec60404_4710_1_4247) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4247 Bool.false (nat_lit 65535999) (ec60404_4710_1_9065 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_9073 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4318 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4258 ec60404_4710_1_4318) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4258 ec60404_4710_1_4318 Bool.false Bool.true (ec60404_4710_1_9067 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_9129 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT ec60404_4710_1_364 (ec60404_4710_1_5211 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2593 ec60404_4710_1_3721) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8400 j D R z m tiny (ec60404_4710_1_8919 j D R z m tiny)

private theorem ec60404_4710_1_9130 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2593 ec60404_4710_1_3721) Bool.true :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9129 j D R z m tiny (ec60404_4710_1_5279 D hd R hr)

private theorem ec60404_4710_1_9131 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 65535999)) ec60404_4710_1_4091) Bool.true :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4091 Bool.true (nat_lit 65535999) (ec60404_4710_1_9130 j D hd R hr z m tiny)

private theorem ec60404_4710_1_9214 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4258 ec60404_4710_1_4318) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_9073 j D hj hd R hr z m tiny (ec60404_4710_1_9019 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_9216 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4671 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4600 ec60404_4710_1_4671) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4600 ec60404_4710_1_4671 Bool.true Bool.true (ec60404_4710_1_9214 j D hj hd R hr z m tiny)

private theorem ec60404_4710_1_9217 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3798 ec60404_4710_1_4108) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_8910 j D R z genericMarker m tiny (ec60404_4710_1_9131 j D hd R hr z m tiny)

private theorem ec60404_4710_1_9257 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4388 ec60404_4710_1_4500) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_8879 j D hj R z m tiny (ec60404_4710_1_9217 j D hd R hr z genericMarker m tiny)

private theorem ec60404_4710_1_9299 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4600 ec60404_4710_1_4671) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_9216 j D hj hd R hr z m tiny (ec60404_4710_1_9257 j D hj hd R hr z genericMarker m tiny)

private theorem ec60404_4710_1_9300_q847_oai :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4776 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4748 ec60404_4710_1_4776) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4748 ec60404_4710_1_4776 Bool.true Bool.true (ec60404_4710_1_9299 j D hj hd R hr z genericMarker m tiny)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9300_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9300_q847_oai
