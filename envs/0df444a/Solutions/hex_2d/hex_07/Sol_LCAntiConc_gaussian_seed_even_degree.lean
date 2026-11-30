-- Prove2me | solution 1 for LCAntiConc.gaussian_seed_even_degree
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:06:58.598191+00:00
-- url     : https://prove2.me/submissions/cdeffc17-a1b4-49ac-8ebd-1115125bd29f

import Mathlib

section -- GaussianSeed


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

def weight (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

def H (n : ℕ) : Polynomial ℝ := (hermite n).map (Int.castRingHom ℝ)

@[simp] theorem H_zero : H 0 = 1 := by simp [H]
@[simp] theorem H_one : H 1 = X := by simp [H]

theorem H_succ (n : ℕ) : H (n + 1) = X * H n - (H n).derivative := by
  simp only [H, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, derivative_map]

theorem derivative_H_succ (n : ℕ) :
    (H (n + 1)).derivative = C ((n : ℝ) + 1) * H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (H (n + 1 + 1)).derivative =
          H (n + 1) + (X * (H (n + 1)).derivative -
            ((H (n + 1)).derivative).derivative) := by
        rw [H_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul]
        ring
      _ = H (n + 1) + C ((n : ℝ) + 1) * (X * H n - (H n).derivative) := by
        rw [ih, derivative_C_mul]
        ring
      _ = C (((n + 1 : ℕ) : ℝ) + 1) * H (n + 1) := by
        rw [← H_succ n, Nat.cast_succ]
        simp only [map_add, map_one]
        ring

theorem integrable_polynomial_weight (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * weight x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    change Integrable (fun x : ℝ => p.eval x * weight x + q.eval x * weight x) at h
    simpa only [eval_add, add_mul] using h
  | monomial n c =>
    have hn : (-1 : ℝ) < (n : ℝ) := by
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) hn
    have h' : Integrable (fun x : ℝ => x ^ n * weight x) := by
      convert h using 1
      ext x
      rw [Real.rpow_natCast]
      congr 1
      unfold weight
      congr 1
      ring
    simpa only [eval_monomial, mul_assoc] using h'.const_mul c

theorem hasDerivAt_weight (x : ℝ) : HasDerivAt weight (-x * weight x) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const (2 : ℝ)).neg.exp
  change HasDerivAt weight
    (weight x * -((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1 / 2)) x at h
  convert h using 1
  ring

theorem hasDerivAt_H_weight (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (H n).eval t * weight t) (-(H (n + 1)).eval x * weight x) x := by
  have h := ((H n).hasDerivAt x).mul (hasDerivAt_weight x)
  change HasDerivAt (fun t : ℝ => (H n).eval t * weight t)
    ((H n).derivative.eval x * weight x + (H n).eval x * (-x * weight x)) x at h
  convert h using 1
  rw [H_succ, eval_sub, eval_mul, eval_X]
  ring

theorem gaussian_integrationByParts (p : Polynomial ℝ) (n : ℕ) :
    (∫ x : ℝ, p.eval x * (H (n + 1)).eval x * weight x) =
      ∫ x : ℝ, p.derivative.eval x * (H n).eval x * weight x := by
  have hu : ∀ x, HasDerivAt p.eval (p.derivative.eval x) x := fun x => p.hasDerivAt x
  have hv := hasDerivAt_H_weight n
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℝ)
    (u := p.eval) (u' := p.derivative.eval)
    (v := fun x : ℝ => (H n).eval x * weight x)
    (v' := fun x : ℝ => -(H (n + 1)).eval x * weight x)
    (fun x _ => hu x) (fun x _ => hv x)
    (by
      change Integrable (fun x : ℝ => p.eval x * (-(H (n + 1)).eval x * weight x))
      simpa only [eval_mul, eval_neg, mul_assoc] using
        integrable_polynomial_weight (p * -(H (n + 1))))
    (by
      change Integrable (fun x : ℝ => p.derivative.eval x * ((H n).eval x * weight x))
      simpa only [eval_mul, mul_assoc] using
        integrable_polynomial_weight (p.derivative * H n))
    (by
      change Integrable (fun x : ℝ => p.eval x * ((H n).eval x * weight x))
      simpa only [eval_mul, mul_assoc] using
        integrable_polynomial_weight (p * H n))
  simp only [mul_neg, neg_mul, ← mul_assoc, integral_neg] at h
  exact neg_injective h

theorem hermite_orthogonality (m n : ℕ) :
    (∫ x : ℝ, (H m).eval x * (H n).eval x * weight x) =
      if m = n then (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      simpa only [H_zero, eval_one, one_mul, Nat.factorial_zero, Nat.cast_one, ↓reduceIte] using
        (show (∫ x : ℝ, weight x) = Real.sqrt (2 * Real.pi) from by
          have hw : weight = (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
            ext x
            unfold weight
            congr 1
            ring
          rw [hw, integral_gaussian]
          congr 1
          ring_nf)
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m)]
      have h := gaussian_integrationByParts (1 : Polynomial ℝ) m
      simp only [derivative_one, eval_one, eval_zero, zero_mul, integral_zero] at h
      simpa using h
  | succ n ih =>
    rw [gaussian_integrationByParts]
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [derivative_H_succ, show (fun x : ℝ =>
        (C ((m : ℝ) + 1) * H m).eval x * (H n).eval x * weight x) =
          (fun x : ℝ => ((m : ℝ) + 1) * ((H m).eval x * (H n).eval x * weight x)) from by
            ext x
            simp only [eval_mul, eval_C]
            ring,
        integral_const_mul, ih]
      by_cases h : m = n
      · subst m
        simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring
      · rw [if_neg h, if_neg (fun ht => h (Nat.succ.inj ht)), mul_zero]

#print axioms hermite_orthogonality

end

end LogConcaveGaussian

end

section -- GaussianKernel


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem H_natDegree (n : ℕ) : (H n).natDegree = n := by
  rw [H, (hermite_monic n).natDegree_map, natDegree_hermite]

theorem H_even (n : ℕ) (x : ℝ) : (H (2 * n)).eval (-x) = (H (2 * n)).eval x := by
  rw [eval_eq_sum, eval_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_pow]
  · have hz := coeff_hermite_of_odd_add (n := 2 * n) (k := i)
      ((even_two.mul_right n).add_odd ho)
    simp only [H, coeff_map, hz, map_zero, zero_mul]

theorem H_eval_zero_step (n : ℕ) :
    (H (n + 1 + 1)).eval 0 = -((n : ℝ) + 1) * (H n).eval 0 := by
  rw [H_succ (n + 1), eval_sub, eval_mul, eval_X, zero_mul, zero_sub,
    derivative_H_succ, eval_mul, eval_C, neg_mul]

def value (k : ℕ) : ℝ := (H (2 * k)).eval 0
def fact (k : ℕ) : ℝ := ((2 * k).factorial : ℝ)
def ratio (k : ℕ) : ℝ := value k ^ 2 / fact k

theorem fact_pos (k : ℕ) : 0 < fact k := by unfold fact; positivity
theorem ratio_nonneg (k : ℕ) : 0 ≤ ratio k := by unfold ratio fact; positivity

theorem value_step (k : ℕ) : value (k + 1) = -(2 * (k : ℝ) + 1) * value k := by
  unfold value
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, H_eval_zero_step]
  push_cast
  rfl

theorem fact_step (k : ℕ) :
    fact (k + 1) = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * fact k := by
  unfold fact
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

theorem ratio_zero : ratio 0 = 1 := by simp [ratio, value, fact]

theorem ratio_step (k : ℕ) : ratio (k + 1) * (2 * (k : ℝ) + 2) = ratio k * (2 * (k : ℝ) + 1) := by
  unfold ratio
  rw [value_step, fact_step]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  field_simp [ne_of_gt (fact_pos k), show (2 * (k : ℝ) + 2) ≠ 0 by positivity,
    show (2 * (k : ℝ) + 1) ≠ 0 by positivity]

theorem ratio_square_bound (k : ℕ) : 1 ≤ ratio k ^ 2 * (4 * (k : ℝ) + 1) := by
  induction k with
  | zero => norm_num [ratio_zero]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hstep := congrArg (fun x : ℝ => x ^ 2) (ratio_step k)
    simp only [mul_pow] at hstep
    have hc : 0 < (2 * (k : ℝ) + 2) ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hc
    calc
      1 * (2 * (k : ℝ) + 2) ^ 2 ≤
          (ratio k ^ 2 * (4 * (k : ℝ) + 1)) * (2 * (k : ℝ) + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right ih hc.le
      _ ≤ (ratio k ^ 2 * (2 * (k : ℝ) + 1) ^ 2) * (4 * (k : ℝ) + 5) := by
        have hd : (2 * (k : ℝ) + 1) ^ 2 * (4 * (k : ℝ) + 5) =
            (4 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ^ 2 + 1 := by ring
        rw [mul_assoc, mul_assoc, hd, mul_add]
        exact le_add_of_nonneg_right (by simpa only [mul_one] using sq_nonneg (ratio k))
      _ = (ratio (k + 1) ^ 2 * (4 * ((k + 1 : ℕ) : ℝ) + 1)) *
          (2 * (k : ℝ) + 2) ^ 2 := by
        rw [← hstep, Nat.cast_succ]
        ring

def kernelValue (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), ratio i

theorem kernelValue_eq (k : ℕ) : kernelValue k = (2 * (k : ℝ) + 1) * ratio k := by
  induction k with
  | zero => simp [kernelValue, ratio_zero]
  | succ k ih =>
    rw [kernelValue, Finset.sum_range_succ]
    change kernelValue k + ratio (k + 1) = _
    rw [ih, Nat.cast_succ]
    linarith [ratio_step k]

theorem kernelValue_nonneg (k : ℕ) : 0 ≤ kernelValue k :=
  Finset.sum_nonneg (fun i _ => ratio_nonneg i)

theorem kernelValue_bound (k : ℕ) :
    Real.sqrt (2 * (k : ℝ) + 1) / 2 ≤ kernelValue k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : Real.sqrt (2 * (k : ℝ) + 1) ^ 2 = 2 * (k : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hsq : (2 * (k : ℝ) + 1) ≤ 4 * kernelValue k ^ 2 := by
    rw [kernelValue_eq, mul_pow]
    have hdiff : (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1) ≤
        4 * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    calc
      (2 * (k : ℝ) + 1) ≤
          (2 * (k : ℝ) + 1) * (ratio k ^ 2 * (4 * (k : ℝ) + 1)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ratio_square_bound k)
          (show 0 ≤ 2 * (k : ℝ) + 1 by positivity)
      _ = ((2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1)) * ratio k ^ 2 := by ring
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hdiff (sq_nonneg (ratio k))
  have hsq' : (Real.sqrt (2 * (k : ℝ) + 1) / 2) ^ 2 ≤ kernelValue k ^ 2 := by
    rw [div_pow, hs]
    nlinarith
  exact (sq_le_sq₀ (by positivity) (kernelValue_nonneg k)).mp hsq'

theorem kernelValue_pos (k : ℕ) : 0 < kernelValue k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact lt_of_lt_of_le (by positivity) (kernelValue_bound k)

def kernelTerm (k : ℕ) : Polynomial ℝ := C (value k / fact k) * H (2 * k)
def kernel (k : ℕ) : Polynomial ℝ := ∑ i ∈ Finset.range (k + 1), kernelTerm i

theorem kernel_eval_zero (k : ℕ) : (kernel k).eval 0 = kernelValue k := by
  rw [kernel, eval_finsetSum, kernelValue]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [kernelTerm, eval_mul, eval_C, ratio]
  change value i / fact i * value i = _
  ring

theorem kernel_even (k : ℕ) (x : ℝ) : (kernel k).eval (-x) = (kernel k).eval x := by
  simp only [kernel, eval_finsetSum, kernelTerm, eval_mul, eval_C, H_even]

theorem kernel_natDegree (k : ℕ) : (kernel k).natDegree ≤ 2 * k := by
  rw [kernel]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  unfold kernelTerm
  apply natDegree_mul_le.trans
  simp only [natDegree_C, zero_add, H_natDegree]
  have hi' := Finset.mem_range.mp hi
  omega

def inner (p q : Polynomial ℝ) : ℝ := ∫ x : ℝ, p.eval x * q.eval x * weight x

theorem inner_add_left (p q r : Polynomial ℝ) : inner (p + q) r = inner p r + inner q r := by
  have hp : Integrable (fun x : ℝ => p.eval x * r.eval x * weight x) := by
    simpa only [eval_mul] using integrable_polynomial_weight (p * r)
  have hq : Integrable (fun x : ℝ => q.eval x * r.eval x * weight x) := by
    simpa only [eval_mul] using integrable_polynomial_weight (q * r)
  unfold inner
  simp only [eval_add, add_mul, integral_add hp hq]

theorem inner_comm (p q : Polynomial ℝ) : inner p q = inner q p := by
  unfold inner
  simp only [mul_comm (p.eval _) (q.eval _)]

theorem inner_const_mul_left (c : ℝ) (p q : Polynomial ℝ) :
    inner (C c * p) q = c * inner p q := by
  unfold inner
  simp only [eval_mul, eval_C, mul_assoc, integral_const_mul]

theorem inner_sum_left (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (q : Polynomial ℝ) :
    inner (∑ i ∈ s, f i) q = ∑ i ∈ s, inner (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, inner_add_left, ih]

theorem inner_sum_right (p : Polynomial ℝ) (s : Finset ℕ) (f : ℕ → Polynomial ℝ) :
    inner p (∑ i ∈ s, f i) = ∑ i ∈ s, inner p (f i) := by
  rw [inner_comm, inner_sum_left]
  exact Finset.sum_congr rfl (fun i _ => inner_comm _ _)

theorem kernelTerm_inner (i j : ℕ) :
    inner (kernelTerm i) (kernelTerm j) =
      if i = j then ratio i * Real.sqrt (2 * Real.pi) else 0 := by
  rw [kernelTerm, kernelTerm, inner_const_mul_left, inner_comm (H (2 * i)),
    inner_const_mul_left, inner]
  rw [hermite_orthogonality]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    unfold ratio fact
    have hn : (((2 * i).factorial : ℕ) : ℝ) ≠ 0 := ne_of_gt (fact_pos i)
    field_simp
  · rw [if_neg h, if_neg (show 2 * j ≠ 2 * i by omega), mul_zero, mul_zero]

theorem kernel_inner (k : ℕ) :
    inner (kernel k) (kernel k) = kernelValue k * Real.sqrt (2 * Real.pi) := by
  rw [kernel, inner_sum_left, kernelValue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum_right]
  simp only [kernelTerm_inner]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j hj hji
    rw [if_neg hji.symm]
  · exact fun h => (h hi).elim

def seed (k : ℕ) : Polynomial ℝ := C (kernelValue k)⁻¹ * kernel k

theorem seed_eval_zero (k : ℕ) : (seed k).eval 0 = 1 := by
  rw [seed, eval_mul, eval_C, kernel_eval_zero, inv_mul_cancel₀ (kernelValue_pos k).ne']

theorem seed_even (k : ℕ) (x : ℝ) : (seed k).eval (-x) = (seed k).eval x := by
  simp only [seed, eval_mul, eval_C, kernel_even]

theorem seed_natDegree (k : ℕ) : (seed k).natDegree ≤ 2 * k := by
  rw [seed]
  apply natDegree_mul_le.trans
  simpa only [natDegree_C, zero_add] using kernel_natDegree k

theorem seed_integral (k : ℕ) :
    (∫ x : ℝ, (seed k).eval x ^ 2 * weight x) = Real.sqrt (2 * Real.pi) / kernelValue k := by
  simp_rw [sq]
  change inner (seed k) (seed k) = _
  rw [seed, inner_const_mul_left, inner_comm (kernel k), inner_const_mul_left,
    kernel_inner]
  field_simp [(kernelValue_pos k).ne']

#print axioms kernel_inner
#print axioms seed_integral

end

end LogConcaveGaussian

end

section -- GaussianScaled


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem gaussian_seed_even_degree (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k ∧ P.eval 0 = 1 ∧
      (∀ x : ℝ, P.eval (-x) = P.eval x) ∧
      (∫ x : ℝ, P.eval x ^ 2 * Real.exp (-a * x ^ 2)) ≤
        2 * Real.sqrt Real.pi / Real.sqrt (a * (2 * (k : ℝ) + 1)) := by
  let b := Real.sqrt (2 * a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb2 : b ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  let P := (seed k).comp (C b * X)
  have hP (x : ℝ) : P.eval x = (seed k).eval (b * x) := by
    simp only [P, eval_comp, eval_mul, eval_C, eval_X]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · unfold P
    apply natDegree_comp_le.trans
    have hlin : (C b * (X : Polynomial ℝ)).natDegree ≤ 1 := by
      simpa only [natDegree_C, zero_add, natDegree_X] using
        (natDegree_mul_le : (C b * (X : Polynomial ℝ)).natDegree ≤ _)
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using seed_natDegree k)
  · simpa only [hP, mul_zero] using seed_eval_zero k
  · intro x
    simpa only [hP, mul_neg] using seed_even k (b * x)
  · let f : ℝ → ℝ := fun x => (seed k).eval x ^ 2 * weight x
    have hfun : (fun x : ℝ => P.eval x ^ 2 * Real.exp (-a * x ^ 2)) =
        fun x => f (b * x) := by
      ext x
      rw [hP]
      simp only [f, weight, mul_pow, hb2]
      congr 2
      ring
    rw [hfun, Measure.integral_comp_mul_left f b]
    have hInt : (∫ x : ℝ, f x) = Real.sqrt (2 * Real.pi) / kernelValue k := seed_integral k
    rw [hInt, smul_eq_mul]
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have h2' : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    have ha' : 0 < Real.sqrt a := by positivity
    have hk' : 0 < Real.sqrt (2 * (k : ℝ) + 1) := by positivity
    have hcalc : (|b⁻¹| * (Real.sqrt (2 * Real.pi) / kernelValue k)) =
        Real.sqrt Real.pi / (Real.sqrt a * kernelValue k) := by
      rw [abs_inv, abs_of_pos hb]
      dsimp [b]
      rw [Real.sqrt_mul h2, Real.sqrt_mul h2]
      field_simp [h2', ha'.ne', (kernelValue_pos k).ne']
    rw [hcalc, Real.sqrt_mul ha.le]
    have hdenom : 0 < Real.sqrt a * kernelValue k := mul_pos ha' (kernelValue_pos k)
    have hdenom' : 0 < Real.sqrt a * Real.sqrt (2 * (k : ℝ) + 1) := mul_pos ha' hk'
    apply (div_le_div_iff₀ hdenom hdenom').mpr
    have hle := mul_le_mul_of_nonneg_left (kernelValue_bound k)
      (show 0 ≤ 2 * Real.sqrt Real.pi * Real.sqrt a by positivity)
    linarith only [show
      Real.sqrt Real.pi * (Real.sqrt a * Real.sqrt (2 * (k : ℝ) + 1)) ≤
        2 * Real.sqrt Real.pi * (Real.sqrt a * kernelValue k) by
      calc
        _ = (2 * Real.sqrt Real.pi * Real.sqrt a) *
            (Real.sqrt (2 * (k : ℝ) + 1) / 2) := by ring
        _ ≤ _ := hle.trans_eq (by ring)]

#print axioms gaussian_seed_even_degree

end

end LogConcaveGaussian

end

open MeasureTheory

theorem solution (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k ∧ P.eval 0 = 1 ∧
      (∀ x : ℝ, P.eval (-x) = P.eval x) ∧
      (∫ x : ℝ, P.eval x ^ 2 * Real.exp (-a * x ^ 2)) ≤
        2 * Real.sqrt Real.pi / Real.sqrt (a * (2 * (k : ℝ) + 1)) := @LogConcaveGaussian.gaussian_seed_even_degree a ha k
