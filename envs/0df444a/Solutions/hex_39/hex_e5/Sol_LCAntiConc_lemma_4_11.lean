-- Prove2me | solution 1 for LCAntiConc.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T10:28:45.534192+00:00
-- url     : https://prove2.me/submissions/ae353d5b-a64b-4a11-a4da-a80fa27e80a3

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

section -- GaussianDerivative


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem exists_H_expansion (N : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ N) :
    ∃ c : ℕ → ℝ, p = ∑ i ∈ Finset.range (N + 1), C (c i) * H i := by
  induction N generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    simpa only [Nat.zero_add, Finset.sum_range_one, H_zero, mul_one] using
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ N ih =>
    let a := p.coeff (N + 1)
    let q := p - C a * H (N + 1)
    have hq : q.natDegree ≤ N := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h | h
      · subst i
        have hlead : (H (N + 1)).coeff (N + 1) = 1 := by
          simp only [H, coeff_map, coeff_hermite_self, map_one]
        simp only [q, coeff_sub, coeff_C_mul, hlead, mul_one, a, sub_self]
      · have hlead : (H (N + 1)).coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rwa [H_natDegree])
        simp only [q, coeff_sub, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (hp.trans_lt h), hlead, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih q hq
    let d := fun i : ℕ => if i = N + 1 then a else c i
    refine ⟨d, ?_⟩
    rw [Finset.sum_range_succ]
    have hd : (∑ i ∈ Finset.range (N + 1), C (d i) * H i) =
        ∑ i ∈ Finset.range (N + 1), C (c i) * H i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [d, if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
    rw [hd, ← hc]
    simp [d, q]

theorem inner_const_mul_const_mul (a b : ℝ) (p q : Polynomial ℝ) :
    inner (C a * p) (C b * q) = a * (b * inner p q) := by
  rw [inner_const_mul_left, inner_comm p, inner_const_mul_left, inner_comm q p]

def hermiteNorm (n : ℕ) : ℝ := (n.factorial : ℝ) * Real.sqrt (2 * Real.pi)

theorem H_diag (i j : ℕ) :
    inner (H i) (H j) = if i = j then hermiteNorm i else 0 := by
  unfold inner hermiteNorm
  rw [hermite_orthogonality]
  split <;> simp_all

theorem H_derivative_diag (i j : ℕ) :
    inner (H i).derivative (H j).derivative =
      if i = j then (i : ℝ) * hermiteNorm i else 0 := by
  cases i <;> cases j
  case zero.zero => simp [inner]
  case zero.succ j => simp [inner]
  case succ.zero i => simp [inner]
  case succ.succ i j =>
    rw [derivative_H_succ, derivative_H_succ, inner_const_mul_const_mul, H_diag]
    by_cases h : i = j
    · subst j
      simp only [ite_true, hermiteNorm, Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul]
      ring
    · rw [if_neg h, if_neg (fun hj => h (Nat.succ.inj hj)), mul_zero, mul_zero]

theorem inner_sum_diagonal (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (d : ℕ → ℝ)
    (h : ∀ i j, inner (f i) (f j) = if i = j then d i else 0) :
    inner (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∑ i ∈ s, d i := by
  rw [inner_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum_right]
  simp only [h]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j hj hji
    rw [if_neg hji.symm]
  · exact fun hni => (hni hi).elim

theorem gaussian_derivative_energy (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N) :
    inner p.derivative p.derivative ≤ (N : ℝ) * inner p p := by
  obtain ⟨c, hc⟩ := exists_H_expansion N p hp
  let f := fun i : ℕ => C (c i) * H i
  let g := fun i : ℕ => C (c i) * (H i).derivative
  let s := Finset.range (N + 1)
  have hbase : inner p p = ∑ i ∈ s, c i ^ 2 * hermiteNorm i := by
    rw [hc]
    change inner (∑ i ∈ s, f i) (∑ i ∈ s, f i) = _
    apply inner_sum_diagonal
    intro i j
    dsimp only [f]
    rw [inner_const_mul_const_mul, H_diag]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · simp only [if_neg h, mul_zero]
  have hd : inner p.derivative p.derivative = ∑ i ∈ s, (i : ℝ) * (c i ^ 2 * hermiteNorm i) := by
    have hsum : p.derivative = ∑ i ∈ s, g i := by
      rw [hc]
      simp only [s, g, map_sum, derivative_C_mul]
    rw [hsum]
    apply inner_sum_diagonal
    intro i j
    dsimp only [g]
    rw [inner_const_mul_const_mul, H_derivative_diag]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · simp only [if_neg h, mul_zero]
  rw [hbase, hd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hiN)
  unfold hermiteNorm
  positivity

#print axioms gaussian_derivative_energy

end

end LogConcaveGaussian

end

section -- GaussianSobolev


open MeasureTheory Polynomial Set
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

def gaussianSlope (p : Polynomial ℝ) : Polynomial ℝ :=
  p.derivative - C (1 / 2 : ℝ) * X * p

theorem gaussianSlope_eval (p : Polynomial ℝ) (x : ℝ) :
    (gaussianSlope p).eval x = p.derivative.eval x - x / 2 * p.eval x := by
  simp only [gaussianSlope, eval_sub, eval_mul, eval_C, eval_X]
  ring

theorem integrable_sq_weight (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x ^ 2 * weight x) := by
  have hshow : (fun x : ℝ => p.eval x ^ 2 * weight x) =
      (fun x : ℝ => (p ^ 2).eval x * weight x) := by
    funext x
    rw [eval_pow]
  rw [hshow]
  exact integrable_polynomial_weight (p ^ 2)

theorem inner_eq_integral_sq (p : Polynomial ℝ) :
    inner p p = ∫ x : ℝ, p.eval x ^ 2 * weight x := by
  simp only [inner, sq]

theorem hasDerivAt_gaussian_sq (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval t ^ 2 * weight t)
      (2 * p.eval x * (gaussianSlope p).eval x * weight x) x := by
  have h := ((p.hasDerivAt x).pow 2).mul (hasDerivAt_weight x)
  change HasDerivAt (fun t : ℝ => p.eval t ^ 2 * weight t)
    ((2 : ℝ) * p.eval x ^ (2 - 1 : ℕ) * p.derivative.eval x * weight x +
      p.eval x ^ 2 * (-x * weight x)) x at h
  convert h using 1
  rw [gaussianSlope_eval]
  ring

theorem inner_self_nonneg (p : Polynomial ℝ) : 0 ≤ inner p p := by
  rw [inner_eq_integral_sq]
  apply integral_nonneg
  intro x
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem gaussian_pointwise_from_energy (p : Polynomial ℝ) (b : ℝ) (hb : 0 < b) (t : ℝ) :
    p.eval t ^ 2 * weight t ≤ b * inner p p + b⁻¹ * inner (gaussianSlope p) (gaussianSlope p) := by
  let f : ℝ → ℝ := fun x => p.eval x ^ 2 * weight x
  let f' : ℝ → ℝ := fun x => 2 * p.eval x * (gaussianSlope p).eval x * weight x
  let g : ℝ → ℝ := fun x => (gaussianSlope p).eval x ^ 2 * weight x
  have hf : Integrable f := integrable_sq_weight p
  have hf' : Integrable f' := by
    simpa only [f', eval_mul, eval_C] using
      integrable_polynomial_weight (C (2 : ℝ) * p * gaussianSlope p)
  have hg : Integrable g := integrable_sq_weight _
  have hD (x : ℝ) : HasDerivAt f (f' x) x := hasDerivAt_gaussian_sq p x
  have hzero := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := t)
    (fun x _ => hD x) hf'.integrableOn hf.integrableOn
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
    (fun x _ => hD x) hf'.integrableOn hzero
  have hfg : Integrable (fun x : ℝ => b * f x + b⁻¹ * g x) := by
    exact (hf.const_mul b).add (hg.const_mul b⁻¹)
  have hmajor (x : ℝ) : f' x ≤ b * f x + b⁻¹ * g x := by
    have h : 2 * p.eval x * (gaussianSlope p).eval x ≤
        b * p.eval x ^ 2 + b⁻¹ * (gaussianSlope p).eval x ^ 2 := by
      apply le_of_mul_le_mul_left _ hb
      rw [mul_add, ← mul_assoc b b⁻¹, mul_inv_cancel₀ hb.ne', one_mul]
      nlinarith only [sq_nonneg (b * p.eval x - (gaussianSlope p).eval x)]
    calc
      f' x ≤ (b * p.eval x ^ 2 + b⁻¹ * (gaussianSlope p).eval x ^ 2) * weight x :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by dsimp only [f, g]; ring
  have h1 : (∫ x in Iic t, f' x) ≤ ∫ x in Iic t, b * f x + b⁻¹ * g x :=
    integral_mono hf'.integrableOn hfg.integrableOn hmajor
  have h2 : (∫ x in Iic t, b * f x + b⁻¹ * g x) ≤ ∫ x, b * f x + b⁻¹ * g x :=
    setIntegral_le_integral hfg (Filter.Eventually.of_forall fun x => by
      dsimp only [f, g]
      unfold weight
      positivity)
  calc
    f t = ∫ x in Iic t, f' x := (sub_zero (f t)).symm.trans hFTC.symm
    _ ≤ ∫ x in Iic t, b * f x + b⁻¹ * g x := h1
    _ ≤ ∫ x, b * f x + b⁻¹ * g x := h2
    _ = _ := by
      rw [integral_add (hf.const_mul b) (hg.const_mul b⁻¹), integral_const_mul, integral_const_mul,
        inner_eq_integral_sq, inner_eq_integral_sq]

theorem gaussianSlope_energy (p : Polynomial ℝ) :
    inner (gaussianSlope p) (gaussianSlope p) ≤ inner p.derivative p.derivative + inner p p / 2 := by
  let f : ℝ → ℝ := fun x => x * p.eval x ^ 2 * weight x
  let f' : ℝ → ℝ := fun x =>
    (p.eval x ^ 2 + 2 * x * p.eval x * p.derivative.eval x - x ^ 2 * p.eval x ^ 2) * weight x
  have hf : Integrable f := by
    have hshow : f = (fun x : ℝ => (X * p ^ 2).eval x * weight x) := by
      funext x
      simp only [f, eval_mul, eval_pow, eval_X]
    rw [hshow]
    exact integrable_polynomial_weight _
  have hf' : Integrable f' := by
    have hshow : f' = (fun x : ℝ =>
        (p ^ 2 + C (2 : ℝ) * X * p * p.derivative - X ^ 2 * p ^ 2).eval x * weight x) := by
      funext x
      simp only [f', eval_mul, eval_pow, eval_X, eval_C, eval_add, eval_sub]
    rw [hshow]
    exact integrable_polynomial_weight _
  have hD (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := ((hasDerivAt_id x).mul ((p.hasDerivAt x).pow 2)).mul (hasDerivAt_weight x)
    change HasDerivAt f
      ((1 * p.eval x ^ 2 + x * ((2 : ℝ) * p.eval x ^ (2 - 1 : ℕ) * p.derivative.eval x)) * weight x +
        x * p.eval x ^ 2 * (-x * weight x)) x at h
    convert h using 1
    dsimp only [f']
    ring
  have hint := integral_eq_zero_of_hasDerivAt_of_integrable hD hf' hf
  let g : ℝ → ℝ := fun x => (gaussianSlope p).eval x ^ 2 * weight x
  let u : ℝ → ℝ := fun x => p.derivative.eval x ^ 2 * weight x
  let v : ℝ → ℝ := fun x => p.eval x ^ 2 * weight x
  have hg : Integrable g := integrable_sq_weight _
  have hu : Integrable u := integrable_sq_weight _
  have hv : Integrable v := integrable_sq_weight _
  have huv : Integrable (fun x => u x + (2 : ℝ)⁻¹ * v x) :=
    hu.add (hv.const_mul _)
  have huvf : Integrable (fun x => u x + (2 : ℝ)⁻¹ * v x - (2 : ℝ)⁻¹ * f' x) :=
    huv.sub (hf'.const_mul _)
  have hInt : (∫ x, u x + (2 : ℝ)⁻¹ * v x - (2 : ℝ)⁻¹ * f' x) =
      inner p.derivative p.derivative + inner p p / 2 := by
    rw [integral_sub huv (hf'.const_mul _), integral_add hu (hv.const_mul _),
      integral_const_mul, integral_const_mul, hint, inner_eq_integral_sq, inner_eq_integral_sq]
    change (∫ x, u x) + (2 : ℝ)⁻¹ * (∫ x, v x) - (2 : ℝ)⁻¹ * 0 =
      (∫ x, u x) + (∫ x, v x) / 2
    ring_nf
  rw [← hInt, inner_eq_integral_sq]
  apply integral_mono hg huvf
  intro x
  dsimp only [g, u, v, f']
  rw [gaussianSlope_eval]
  have h := mul_nonneg (sq_nonneg (x * p.eval x)) (Real.exp_pos (-(x ^ 2 / 2))).le
  change 0 ≤ (x * p.eval x) ^ 2 * weight x at h
  linarith only [show
    (p.derivative.eval x ^ 2 * weight x + (2 : ℝ)⁻¹ * (p.eval x ^ 2 * weight x) -
          (2 : ℝ)⁻¹ * ((p.eval x ^ 2 + 2 * x * p.eval x * p.derivative.eval x -
            x ^ 2 * p.eval x ^ 2) * weight x)) -
      (p.derivative.eval x - x / 2 * p.eval x) ^ 2 * weight x =
      (1 / 4 : ℝ) * ((x * p.eval x) ^ 2 * weight x) by ring, h]

#print axioms gaussian_pointwise_from_energy
#print axioms gaussianSlope_energy

end

end LogConcaveGaussian

end

section -- GaussianEvaluation


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem gaussian_polynomial_evaluation (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N)
    (t : ℝ) : p.eval t ^ 2 * weight t ≤ 2 * Real.sqrt ((N : ℝ) + 1) * inner p p := by
  let b := Real.sqrt ((N : ℝ) + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb2 : b ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hp' := gaussian_derivative_energy p N hp
  have hE : inner (gaussianSlope p) (gaussianSlope p) ≤ b ^ 2 * inner p p := by
    have h₀ := inner_self_nonneg p
    calc
      _ ≤ inner p.derivative p.derivative + inner p p / 2 := gaussianSlope_energy p
      _ ≤ (N : ℝ) * inner p p + inner p p / 2 := add_le_add hp' le_rfl
      _ ≤ b ^ 2 * inner p p := by rw [hb2]; linarith
  calc
    _ ≤ b * inner p p + b⁻¹ * inner (gaussianSlope p) (gaussianSlope p) :=
      gaussian_pointwise_from_energy p b hb t
    _ ≤ b * inner p p + b⁻¹ * (b ^ 2 * inner p p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hb.le))
    _ = 2 * b * inner p p := by
      field_simp [hb.ne']
      <;> ring

theorem iterated_derivative_natDegree_le (p : Polynomial ℝ) (r : ℕ) :
    ((⇑Polynomial.derivative)^[r] p).natDegree ≤ p.natDegree := by
  induction r with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (((⇑Polynomial.derivative)^[n] p).natDegree_derivative_le.trans (Nat.sub_le _ _)).trans ih

theorem gaussian_iterated_derivative_energy (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N)
    (r : ℕ) :
    inner ((⇑Polynomial.derivative)^[r] p) ((⇑Polynomial.derivative)^[r] p) ≤
      ((N : ℝ) + 1) ^ r * inner p p := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hd := (iterated_derivative_natDegree_le p n).trans hp
    calc
      _ ≤ (N : ℝ) * inner ((⇑Polynomial.derivative)^[n] p) ((⇑Polynomial.derivative)^[n] p) :=
        gaussian_derivative_energy _ N hd
      _ ≤ ((N : ℝ) + 1) * inner ((⇑Polynomial.derivative)^[n] p) ((⇑Polynomial.derivative)^[n] p) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inner_self_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem gaussian_iterated_derivative_evaluation (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N)
    (r : ℕ) (t : ℝ) :
    ((⇑Polynomial.derivative)^[r] p).eval t ^ 2 * weight t ≤
      2 * Real.sqrt ((N : ℝ) + 1) * (((N : ℝ) + 1) ^ r * inner p p) := by
  have hd := (iterated_derivative_natDegree_le p r).trans hp
  exact (gaussian_polynomial_evaluation _ N hd t).trans
    (mul_le_mul_of_nonneg_left (gaussian_iterated_derivative_energy p N hp r) (by positivity))

#print axioms gaussian_polynomial_evaluation
#print axioms gaussian_iterated_derivative_evaluation

end

end LogConcaveGaussian

end

section -- GaussianBoundedSquare


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

private theorem abs_mul_weight_le {x y w m b : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hx : x ^ 2 * w ≤ m) (hy : y ^ 2 * w ≤ m * b ^ 2) :
    |x * y| * w ≤ m * b := by
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hm hb)).mp
  calc
    (|x * y| * w) ^ 2 = (x ^ 2 * w) * (y ^ 2 * w) := by
      rw [mul_pow, sq_abs]
      ring
    _ ≤ m * (m * b ^ 2) :=
      mul_le_mul hx hy (mul_nonneg (sq_nonneg _) hw) hm
    _ = (m * b) ^ 2 := by ring

private theorem eval_square_derivative (p : ℝ[X]) (t : ℝ) :
    (derivative ((C (2 : ℝ) * p) ^ 2)).eval t = 8 * (p.eval t * p.derivative.eval t) := by
  simp only [sq, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul, eval_C]
  ring

private theorem eval_square_second (p : ℝ[X]) (t : ℝ) :
    (derivative (derivative ((C (2 : ℝ) * p) ^ 2))).eval t =
      8 * ((p.derivative.eval t) ^ 2 + p.eval t * p.derivative.derivative.eval t) := by
  simp only [sq, derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, eval_add, eval_mul, eval_C]
  ring

theorem gaussian_standard_square_bounds (k : ℕ) :
    let B := Real.sqrt (2 * (k : ℝ) + 1)
    let A := 64 * Real.sqrt (2 * Real.pi)
    ∃ q : Polynomial ℝ,
      (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
      (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ q.eval 0 = 4 ∧
      q.natDegree ≤ 2 * (2 * k) ∧
      (∫ t, q.eval t * weight t) ≤ A / B ∧
      (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| * weight t ≤ A * B ^ r) := by
  let p := seed k
  let q := (C (2 : ℝ) * p) ^ 2
  let b := Real.sqrt (2 * (k : ℝ) + 1)
  let m := 4 * Real.sqrt (2 * Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hb2 : b ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hbcast : ((2 * k : ℕ) : ℝ) + 1 = b ^ 2 := by rw [hb2]; push_cast; rfl
  have hnorm : inner p p = Real.sqrt (2 * Real.pi) / kernelValue k := by
    rw [inner_eq_integral_sq]
    exact seed_integral k
  have hnorm_le : inner p p ≤ (m / 2) / b := by
    rw [hnorm]
    have hK := kernelValue_bound k
    change b / 2 ≤ kernelValue k at hK
    have hhalf : 0 < b / 2 := by positivity
    calc
      _ ≤ Real.sqrt (2 * Real.pi) / (b / 2) :=
        (div_le_div_iff_of_pos_left (by positivity) (kernelValue_pos k) hhalf).mpr hK
      _ = _ := by dsimp [m]; field_simp; ring
  have p_bound (r : ℕ) (t : ℝ) :
      ((⇑Polynomial.derivative)^[r] p).eval t ^ 2 * weight t ≤ m * (b ^ 2) ^ r := by
    have hp := gaussian_iterated_derivative_evaluation p (2 * k) (seed_natDegree k) r t
    rw [hbcast, Real.sqrt_sq hb.le] at hp
    refine hp.trans ?_
    calc
      2 * b * ((b ^ 2) ^ r * inner p p) ≤ 2 * b * ((b ^ 2) ^ r * (m / 2 / b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le (by positivity)) (by positivity)
      _ = _ := by field_simp
  let A := 64 * Real.sqrt (2 * Real.pi)
  have hAm : A = 16 * m := by dsimp [A, m]; ring
  have evalq (t : ℝ) : q.eval t = 4 * p.eval t ^ 2 := by
    simp only [q, eval_pow, eval_mul, eval_C]
    ring
  change ∃ q' : Polynomial ℝ, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨q, ⟨C 2 * p, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [eval_mul, eval_C, p, seed_even]
  · intro t
    rw [evalq, evalq]
    unfold p
    rw [seed_even]
  · intro t
    rw [evalq]
    positivity
  · rw [evalq, show p.eval 0 = 1 from seed_eval_zero k]
    norm_num
  · apply natDegree_pow_le.trans
    apply Nat.mul_le_mul_left
    apply natDegree_mul_le.trans
    simpa only [natDegree_C, zero_add] using seed_natDegree k
  · have heq : (fun t : ℝ => q.eval t * weight t) = fun t => 4 * (p.eval t ^ 2 * weight t) := by
      funext t
      rw [evalq, mul_assoc]
    rw [heq, integral_const_mul, ← inner_eq_integral_sq]
    calc
      _ ≤ 4 * ((m / 2) / b) :=
        mul_le_mul_of_nonneg_left hnorm_le (by norm_num)
      _ ≤ _ := by
        change 4 * (m / 2 / b) ≤ A / b
        rw [hAm]
        apply (le_div_iff₀ hb).mpr
        rw [show 4 * (m / 2 / b) * b = 2 * m by field_simp; ring]
        linarith
  · intro r hr t
    have h₀ : p.eval t ^ 2 * weight t ≤ m := by
      simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using p_bound 0 t
    have h₁ : p.derivative.eval t ^ 2 * weight t ≤ m * b ^ 2 := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, pow_one] using p_bound 1 t
    have h₂ : p.derivative.derivative.eval t ^ 2 * weight t ≤ m * (b ^ 2) ^ 2 := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using p_bound 2 t
    have hw : 0 ≤ weight t := (Real.exp_pos _).le
    have pair₁ := abs_mul_weight_le hw hm.le hb.le h₀ h₁
    have pair₂ := abs_mul_weight_le hw hm.le (sq_nonneg b) h₀ h₂
    interval_cases r
    · simp only [Function.iterate_zero_apply, evalq, abs_of_nonneg (by positivity : 0 ≤ 4 * p.eval t ^ 2),
        mul_assoc, pow_zero, mul_one]
      change 4 * (p.eval t ^ 2 * weight t) ≤ A
      rw [hAm]
      linarith
    · change |(derivative q).eval t| * weight t ≤ A * b ^ 1
      rw [show (derivative q).eval t = 8 * (p.eval t * p.derivative.eval t) from
        eval_square_derivative p t, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        mul_assoc, pow_one, hAm]
      linarith only [pair₁, mul_nonneg hm.le hb.le]
    · change |(derivative (derivative q)).eval t| * weight t ≤ A * b ^ 2
      rw [show (derivative (derivative q)).eval t =
          8 * (p.derivative.eval t ^ 2 + p.eval t * p.derivative.derivative.eval t) from
        eval_square_second p t, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        mul_assoc, hAm]
      have hadd := mul_le_mul_of_nonneg_right
        (abs_add_le (p.derivative.eval t ^ 2) (p.eval t * p.derivative.derivative.eval t))
        (Real.exp_pos (-(t ^ 2 / 2))).le
      rw [← show weight t = Real.exp (-(t ^ 2 / 2)) from rfl, add_mul,
        abs_of_nonneg (sq_nonneg (p.derivative.eval t))] at hadd
      linarith only [h₁, pair₂, hadd]

#print axioms gaussian_standard_square_bounds

end

end LogConcaveGaussian

end

section -- GaussianSquareScale


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem derivative_dilate (p : Polynomial ℝ) (b : ℝ) :
    derivative (p.comp (C b * X)) = C b * (p.derivative.comp (C b * X)) := by
  rw [derivative_comp, derivative_C_mul_X]

theorem iterated_derivative_dilate (p : Polynomial ℝ) (b : ℝ) (r : ℕ) :
    (⇑Polynomial.derivative)^[r] (p.comp (C b * X)) =
      C (b ^ r) * (((⇑Polynomial.derivative)^[r] p).comp (C b * X)) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul,
      derivative_dilate, ← mul_assoc, ← map_mul, pow_succ]

theorem natDegree_dilate_le (p : Polynomial ℝ) (b : ℝ) :
    (p.comp (C b * X)).natDegree ≤ p.natDegree := by
  apply natDegree_comp_le.trans
  have hlin : (C b * (X : Polynomial ℝ)).natDegree ≤ 1 := by
    simpa only [natDegree_C, zero_add, natDegree_X] using
      (natDegree_mul_le : (C b * (X : Polynomial ℝ)).natDegree ≤ _)
  simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree hlin

def gaussianSquareConstant : ℝ := 128 * Real.sqrt (2 * Real.pi)

theorem gaussianSquareConstant_pos : 0 < gaussianSquareConstant := by
  unfold gaussianSquareConstant
  positivity

theorem gaussian_scaled_square_bounds (a : ℝ) (ha : 0 < a) (k : ℕ) :
    let B := Real.sqrt (a * (2 * (k : ℝ) + 1))
    let A := gaussianSquareConstant
    ∃ q : Polynomial ℝ,
      (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
      (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ q.eval 0 = 4 ∧
      q.natDegree ≤ 2 * (2 * k) ∧
      (∫ t, q.eval t * Real.exp (-a * t ^ 2)) ≤ A / B ∧
      (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| *
        Real.exp (-a * t ^ 2) ≤ A * B ^ r) := by
  obtain ⟨q, ⟨p, hp, hpq⟩, hqe, hqnn, hq0, hqdeg, hqint, hqd⟩ :=
    gaussian_standard_square_bounds k
  let b := Real.sqrt (2 * a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb2 : b ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  let B₀ := Real.sqrt (2 * (k : ℝ) + 1)
  let B := Real.sqrt (a * (2 * (k : ℝ) + 1))
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let A := 64 * Real.sqrt (2 * Real.pi)
  have hA : 0 < A := by dsimp [A]; positivity
  have haA : gaussianSquareConstant = 2 * A := by dsimp [gaussianSquareConstant, A]; ring
  have hbB : b * B₀ = Real.sqrt 2 * B := by
    dsimp [B₀, B, b]
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_mul ha.le]
    ring
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2lo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2hi : Real.sqrt (2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  let Q := q.comp (C b * X)
  have hQ (t : ℝ) : Q.eval t = q.eval (b * t) := by
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X]
  have w (t : ℝ) : Real.exp (-a * t ^ 2) = weight (b * t) := by
    simp only [weight, mul_pow, hb2]
    congr 1
    ring
  dsimp only
  refine ⟨Q, ⟨p.comp (C b * X), ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simpa only [eval_comp, eval_mul, eval_C, eval_X, mul_neg] using hp (b * t)
  · simp only [Q, hpq, pow_comp]
  · intro t
    simpa only [hQ, mul_neg] using hqe (b * t)
  · intro t
    simpa only [hQ] using hqnn (b * t)
  · simpa only [hQ, mul_zero] using hq0
  · exact (natDegree_dilate_le q b).trans hqdeg
  · let f : ℝ → ℝ := fun t => q.eval t * weight t
    have hfun : (fun t : ℝ => Q.eval t * Real.exp (-a * t ^ 2)) = fun t => f (b * t) := by
      funext t
      rw [hQ, w]
    rw [hfun, Measure.integral_comp_mul_left f b, smul_eq_mul, abs_inv, abs_of_pos hb, haA]
    change b⁻¹ * (∫ t, f t) ≤ (2 * A) / B
    calc
      _ ≤ b⁻¹ * (A / B₀) := mul_le_mul_of_nonneg_left hqint (inv_nonneg.mpr hb.le)
      _ = A / (b * B₀) := by field_simp [hb.ne', hB₀.ne']
      _ = A / (Real.sqrt 2 * B) := by rw [hbB]
      _ ≤ A / B := by
        apply (div_le_div_iff_of_pos_left hA (by positivity) hB).mpr
        exact le_mul_of_one_le_left hB.le hs2lo
      _ ≤ _ := by
        apply (div_le_div_iff_of_pos_right hB).mpr
        linarith
  · intro r hr t
    have heval : ((⇑Polynomial.derivative)^[r] Q).eval t =
        b ^ r * ((⇑Polynomial.derivative)^[r] q).eval (b * t) := by
      simp only [Q, iterated_derivative_dilate, eval_mul, eval_C, eval_comp, eval_X]
    have hs : Real.sqrt (2 : ℝ) ^ r ≤ 2 := by
      interval_cases r
      · norm_num
      · simpa only [pow_one] using hs2hi
      · rw [hs2]
    rw [heval, abs_mul, abs_of_nonneg (pow_nonneg hb.le _), mul_assoc, w, haA]
    change b ^ r * (|((⇑Polynomial.derivative)^[r] q).eval (b * t)| * weight (b * t)) ≤ (2 * A) * B ^ r
    calc
      _ ≤ b ^ r * (A * B₀ ^ r) :=
        mul_le_mul_of_nonneg_left (hqd r hr (b * t)) (pow_nonneg hb.le _)
      _ = A * (b * B₀) ^ r := by rw [mul_pow]; ring
      _ = (A * B ^ r) * Real.sqrt 2 ^ r := by rw [hbB, mul_pow]; ring
      _ ≤ (A * B ^ r) * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

#print axioms gaussian_scaled_square_bounds

end

end LogConcaveGaussian

end

section -- NearOrigin


namespace LCMajorant

theorem one_le_eval_of_derivative_bound (q : Polynomial ℝ) {δ K : ℝ}
    (hq : q.eval 0 = 4)
    (hderiv : ∀ t : ℝ, |t| ≤ δ → |q.derivative.eval t| ≤ K)
    (hK : δ * K ≤ 3) {t : ℝ} (ht : |t| ≤ δ) : 1 ≤ q.eval t := by
  have hδ : 0 ≤ δ := (abs_nonneg t).trans ht
  have h₀ : (0 : ℝ) ∈ Set.Icc (-δ) δ := abs_le.mp (by simpa using hδ)
  have hKt : 0 ≤ K := (abs_nonneg _).trans (hderiv 0 (by simpa using hδ))
  have hmean := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => q.eval x) (f' := fun x : ℝ => q.derivative.eval x)
    (fun x _ => (q.hasDerivAt x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hderiv x (abs_le.mpr hx))
    h₀ (show t ∈ Set.Icc (-δ) δ from abs_le.mp ht)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, hq] at hmean
  have hbound : |q.eval t - 4| ≤ 3 :=
    hmean.trans ((mul_le_mul_of_nonneg_left ht hKt).trans (by rwa [mul_comm]))
  linarith [(abs_le.mp hbound).1]

private theorem exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 :=
  (Real.exp_le_exp.mpr hx).trans (by
    have h := Real.exp_bound_div_one_sub_of_interval
      (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h)

theorem laplace_weight_inv_le_two {a δ t : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hδ : δ ≤ 1 / 2) (ht : |t| ≤ δ) : (Real.exp (-a * |t|))⁻¹ ≤ 2 := by
  rw [← Real.exp_neg, neg_mul, neg_neg]
  apply exp_le_two_of_le_half
  calc
    a * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right ha₁ (abs_nonneg t)
    _ ≤ 1 / 2 := by simpa using ht.trans hδ

theorem gaussian_weight_inv_le_two {a δ t : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hδ : δ ≤ 1 / 2) (ht : |t| ≤ δ) : (Real.exp (-a * t ^ 2))⁻¹ ≤ 2 := by
  rw [← Real.exp_neg, neg_mul, neg_neg]
  apply exp_le_two_of_le_half
  have htsq : |t| ^ 2 ≤ |t| := by
    have h : |t| * |t| ≤ 1 * |t| :=
      mul_le_mul_of_nonneg_right ((ht.trans hδ).trans (by norm_num)) (abs_nonneg t)
    simpa [pow_two] using h
  calc
    a * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right ha₁ (sq_nonneg t)
    _ = |t| ^ 2 := by rw [one_mul, sq_abs]
    _ ≤ 1 / 2 := htsq.trans (ht.trans hδ)

#print axioms one_le_eval_of_derivative_bound
#print axioms laplace_weight_inv_le_two
#print axioms gaussian_weight_inv_le_two

end LCMajorant

end

section -- ScaleChoice


namespace MajorantScale

private theorem exists_even_between (x : ℝ) (hx : 0 < x) :
    ∃ N : ℕ, 2 ≤ N ∧ Even N ∧ x ≤ (N : ℝ) ∧ (N : ℝ) < x + 2 := by
  let n := ⌈x / 2⌉₊
  have hle : x / 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hlt : (n : ℝ) < x / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn : 1 ≤ n := by
    by_contra! h
    have hz : n = 0 := by omega
    simp only [hz, Nat.cast_zero] at hle
    linarith
  refine ⟨2 * n, by omega, ⟨n, by omega⟩, ?_, ?_⟩ <;>
    push_cast <;> linarith

/-- Even degrees give Laplace bandwidth within a factor of two of the desired scale. -/
theorem laplace_select (a δ c : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hcδ : 4 * δ ≤ c) :
    ∃ N : ℕ, 2 ≤ N ∧ Even N ∧
      c / (2 * δ) ≤ a * Real.log ((N : ℝ) + 2) ∧
      a * Real.log ((N : ℝ) + 2) ≤ c / δ ∧
      2 * (N : ℝ) ≤ Real.exp ((2 * c) / (a * δ)) := by
  let r := c / (a * δ)
  let e := Real.exp (r / 2)
  have had : 0 < a * δ := mul_pos ha hδ
  have had' : a * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 hδ.le
  have hr : 4 ≤ r := (le_div_iff₀ had).2 (by linarith)
  have he : 3 ≤ e := by
    dsimp only [e]
    linarith [Real.add_one_le_exp (r / 2)]
  obtain ⟨N, hN, hnEven, hlow, hhigh⟩ := exists_even_between e (by linarith)
  have heSq : e ^ 2 = Real.exp r := by
    rw [pow_two]
    dsimp only [e]
    rw [← Real.exp_add]
    congr 1
    ring
  have hinput : (N : ℝ) + 2 ≤ Real.exp r := by
    rw [← heSq]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ e + 2 by linarith)]
  have hNpos : 0 < (N : ℝ) + 2 := by positivity
  have hlogLow : r / 2 ≤ Real.log ((N : ℝ) + 2) :=
    (Real.le_log_iff_exp_le hNpos).2 (by linarith)
  have hlogHigh : Real.log ((N : ℝ) + 2) ≤ r :=
    (Real.log_le_iff_le_exp hNpos).2 hinput
  have haLow : a * (r / 2) = c / (2 * δ) := by
    dsimp only [r]
    field_simp
  have haHigh : a * r = c / δ := by
    dsimp only [r]
    field_simp
  refine ⟨N, hN, hnEven, ?_, ?_, ?_⟩
  · rw [← haLow]
    exact mul_le_mul_of_nonneg_left hlogLow ha.le
  · rw [← haHigh]
    exact mul_le_mul_of_nonneg_left hlogHigh ha.le
  · have hexp : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hr' : (2 * c) / (a * δ) = r + r := by dsimp only [r]; ring
    rw [hr', Real.exp_add]
    calc
      2 * (N : ℝ) ≤ 2 * Real.exp r := by linarith
      _ ≤ Real.exp r * Real.exp r :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)

/-- Even degrees give Gaussian bandwidth within a factor of two of the desired scale. -/
theorem gaussian_select (a δ c : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hcδ : 4 * δ ≤ c) :
    ∃ N : ℕ, 2 ≤ N ∧ Even N ∧
      c / (2 * δ) ≤ Real.sqrt (a * ((N : ℝ) + 1)) ∧
      Real.sqrt (a * ((N : ℝ) + 1)) ≤ c / δ ∧
      2 * (N : ℝ) ≤ (2 * c ^ 2) / (a * δ ^ 2) := by
  let u := c / δ
  let x := u ^ 2 / (4 * a)
  have hu : 4 ≤ u := (le_div_iff₀ hδ).2 hcδ
  have hupos : 0 < u := by linarith
  have hxpos : 0 < x := by dsimp only [x]; positivity
  have huHalf : c / (2 * δ) = u / 2 := by dsimp only [u]; ring
  have hax : a * x = u ^ 2 / 4 := by
    dsimp only [x]
    field_simp
  obtain ⟨N, hN, hnEven, hlow, hhigh⟩ := exists_even_between x hxpos
  have hlowSq : (u / 2) ^ 2 ≤ a * ((N : ℝ) + 1) := by
    calc
      (u / 2) ^ 2 = a * x := by rw [hax]; ring
      _ ≤ a * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hhighSq : a * ((N : ℝ) + 1) ≤ u ^ 2 := by
    calc
      a * ((N : ℝ) + 1) ≤ a * (x + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = u ^ 2 / 4 + 3 * a := by rw [mul_add, hax]; ring
      _ ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 4)]
  refine ⟨N, hN, hnEven, ?_, ?_, ?_⟩
  · rw [huHalf]
    exact Real.le_sqrt_of_sq_le hlowSq
  · exact Real.sqrt_le_iff.mpr ⟨hupos.le, hhighSq⟩
  · calc
      2 * (N : ℝ) ≤ 2 * u ^ 2 / a := by
        apply (le_div_iff₀ ha).2
        nlinarith
      _ = (2 * c ^ 2) / (a * δ ^ 2) := by
        dsimp only [u]
        field_simp

end MajorantScale

#print axioms MajorantScale.laplace_select
#print axioms MajorantScale.gaussian_select

end

section -- GaussianMajorant


open MeasureTheory Polynomial
open scoped BigOperators Real

namespace LogConcaveGaussian

noncomputable section

theorem lemma_4_11_gaussian :
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2) := by
  let A := gaussianSquareConstant
  have hA : 0 < A := gaussianSquareConstant_pos
  let c := min 1 (1 / (2 * A))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcA : c ≤ 1 / (2 * A) := min_le_right _ _
  let C := max A (max (2 * A / c) (2 * c ^ 2))
  have hCA : A ≤ C := le_max_left _ _
  have hCint : 2 * A / c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCdeg : 2 * c ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let δ₀ := min (1 / 2 : ℝ) (c / 4)
  refine ⟨C, hA.trans_le hCA, δ₀, lt_min (by norm_num) (by positivity), ?_⟩
  intro a ha ha1 δ hδ hδ₀
  have hδhalf : δ ≤ 1 / 2 := hδ₀.le.trans (min_le_left _ _)
  have hcδ : 4 * δ ≤ c := by
    have h := hδ₀.le.trans (min_le_right (1 / 2 : ℝ) (c / 4))
    linarith
  obtain ⟨N, hN, ⟨k, hk⟩, hlow, hhigh, hdegree⟩ :=
    MajorantScale.gaussian_select a δ c ha ha1 hδ hcδ
  have hNk : N = 2 * k := by omega
  clear hk
  subst N
  push_cast at hlow hhigh hdegree
  let B := Real.sqrt (a * (2 * (k : ℝ) + 1))
  have hB : 0 < B := by dsimp [B]; positivity
  change c / (2 * δ) ≤ B at hlow
  change B ≤ c / δ at hhigh
  obtain ⟨q, hq, hqe, hqnn, hq0, hqdeg, hqint, hqd⟩ := gaussian_scaled_square_bounds a ha k
  have hweighted (r : ℕ) (hr : r ≤ 2) (t : ℝ) :
      |((⇑Polynomial.derivative)^[r] q).eval t| ≤ A * B ^ r * (Real.exp (-a * t ^ 2))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (hqd r hr t)
  have hnear (t : ℝ) (ht : |t| ≤ δ) : |q.derivative.eval t| ≤ 2 * A * B := by
    have ht' := LCMajorant.gaussian_weight_inv_le_two ha ha1 hδhalf ht
    have h₁ := hweighted 1 (by omega) t
    simp only [Function.iterate_one, pow_one] at h₁
    calc
      _ ≤ A * B * (Real.exp (-a * t ^ 2))⁻¹ := h₁
      _ ≤ A * B * 2 := mul_le_mul_of_nonneg_left ht' (mul_nonneg hA.le hB.le)
      _ = _ := by ring
  have hsmall : δ * (2 * A * B) ≤ 3 := by
    calc
      _ ≤ δ * (2 * A * (c / δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhigh (by positivity)) hδ.le
      _ = 2 * A * c := by field_simp
      _ ≤ 1 := by
        have h := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp hcA
        linarith
      _ ≤ 3 := by norm_num
  have hs : B ≤ δ⁻¹ := by
    calc
      _ ≤ c / δ := hhigh
      _ ≤ 1 / δ := (div_le_div_iff_of_pos_right hδ).mpr hc1
      _ = _ := one_div _
  refine ⟨q, hq, hqe, hqnn, fun t ht => LCMajorant.one_le_eval_of_derivative_bound q hq0 hnear hsmall ht,
    ?_, ?_, ?_⟩
  · calc
      _ ≤ A / B := hqint
      _ ≤ A / (c / (2 * δ)) := (div_le_div_iff_of_pos_left hA hB (by positivity)).mpr hlow
      _ = (2 * A / c) * δ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCint hδ.le
  · intro r hr t
    refine (hweighted r hr t).trans ?_
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.exp_nonneg _))
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul hCA (pow_le_pow_left₀ hB.le hs _) (pow_nonneg hB.le _) (hA.le.trans hCA)
  · calc
      _ ≤ ((2 * (2 * k) : ℕ) : ℝ) := by exact_mod_cast hqdeg
      _ ≤ (2 * c ^ 2) / (a * δ ^ 2) := by push_cast; exact hdegree
      _ ≤ _ := (div_le_div_iff_of_pos_right (by positivity)).mpr hCdeg

#print axioms lemma_4_11_gaussian

end

end LogConcaveGaussian

end

section -- SquareMajorant


open Polynomial MeasureTheory

namespace LCMajorant

/-- The three weighted estimates used in the source's majorant construction. -/
structure WeightedEstimates (w : ℝ → ℝ) (N : ℕ) (B A : ℝ) : Prop where
  seed : ∃ P : Polynomial ℝ, P.natDegree ≤ N ∧ P.eval 0 = 1 ∧
    (∀ t, P.eval (-t) = P.eval t) ∧ (∫ t, (P.eval t)^2 * w t) ≤ A/B
  evaluation : ∀ P : Polynomial ℝ, P.natDegree ≤ N → ∀ t,
    (P.eval t)^2 * w t ≤ A*B*(∫ s, (P.eval s)^2 * w s)
  derivative : ∀ R : Polynomial ℝ, R.natDegree ≤ 2*N → ∀ M : ℝ,
    (∀ t, |R.eval t| *w t ≤ M) → ∀ t, |R.derivative.eval t| *w t ≤ A*B*M

theorem square_from_weighted_estimates (w : ℝ → ℝ) (N : ℕ) (B A : ℝ)
    (hB : 0 < B) (hA : 0 ≤ A) (h : WeightedEstimates w N B A) :
    ∃ q : Polynomial ℝ,
      (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p^2) ∧
      (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ q.eval 0 = 4 ∧
      q.natDegree ≤ 2*N ∧ (∫ t, q.eval t * w t) ≤ 4*A/B ∧
      ∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| *w t ≤
        (4*A^2)*(A*B)^r := by
  obtain ⟨P, hPdeg, hP0, hPeven, hPmass⟩ := h.seed
  let p : Polynomial ℝ := C 2 * P
  let q : Polynomial ℝ := p ^ 2
  have peval (t : ℝ) : p.eval t = 2*P.eval t := by simp [p]
  have qeval (t : ℝ) : q.eval t = 4*(P.eval t)^2 := by simp only [q, eval_pow, peval]; ring
  have hn (t : ℝ) : 0 ≤ q.eval t := by rw [qeval]; positivity
  have qp : p.natDegree ≤ N := by
    apply (natDegree_mul_le).trans
    simpa using hPdeg
  have qdeg : q.natDegree ≤ 2*N := by
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 qp)
  have qmass : (∫ t, q.eval t * w t) ≤ 4*A/B := by
    simp_rw [qeval, mul_assoc]
    rw [integral_const_mul]
    simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left hPmass (by norm_num : (0:ℝ) ≤ 4)
  have qbase (t : ℝ) : |q.eval t| *w t ≤ 4*A^2 := by
    rw [abs_of_nonneg (hn t),qeval,mul_assoc]
    calc
      _ ≤ 4*(A*B*(∫ s, (P.eval s)^2*w s)) := mul_le_mul_of_nonneg_left (h.evaluation P hPdeg t) (by norm_num)
      _ ≤ 4*(A*B*(A/B)) := by gcongr
      _ = _ := by field_simp
  have dbase := h.derivative q qdeg (4*A^2) qbase
  have dd := h.derivative q.derivative (q.natDegree_derivative_le.trans ((Nat.sub_le _ _).trans qdeg)) (A*B*(4*A^2)) dbase
  refine ⟨q, ⟨p, fun t => by rw [peval,peval,hPeven], rfl⟩, ?_, hn, ?_, qdeg, qmass, ?_⟩
  · intro t; rw [qeval,qeval,hPeven]
  · rw [qeval,hP0]; norm_num
  · intro r hr t
    interval_cases r
    · simpa using qbase t
    · simpa only [Function.iterate_one, pow_one, mul_comm] using dbase t
    · change |q.derivative.derivative.eval t| *w t ≤ _
      exact (dd t).trans_eq (by ring)

end LCMajorant

end

section -- ScaledSquare


open Polynomial MeasureTheory

namespace LCMajorant

theorem scaled_square (w : ℝ → ℝ) (N : ℕ) {A B c δ C₀ : ℝ}
    (hA : 1 ≤ A) (hc : 0 < c) (hδ : 0 < δ)
    (hlo : c/(2*δ) ≤ B) (hhi : B ≤ c/δ)
    (hsmall : A*c*(4*A^2) ≤ 1)
    (hCmass : 8*A/c ≤ C₀) (hCsup : 4*A^2 ≤ C₀)
    (hw : ∀ t, 0 < w t) (hinv : ∀ t, |t| ≤ δ → (w t)⁻¹ ≤ 2)
    (hest : WeightedEstimates w N B A) :
    ∃ q : Polynomial ℝ,
      (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p^2) ∧
      (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧
      (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
      (∫ t, q.eval t * w t) ≤ C₀*δ ∧
      (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
        C₀*δ ^ (-(r : ℤ))*(w t)⁻¹) ∧ q.natDegree ≤ 2*N := by
  have hA₀ : 0 ≤ A := by linarith
  have hB : 0 < B := (div_pos hc (by positivity)).trans_le hlo
  obtain ⟨q,hp,heven,hn,h0,hdeg,hm,hd⟩ := square_from_weighted_estimates w N B A hB hA₀ hest
  let S : ℝ := 4*A^2
  have Sone : 1 ≤ S := by dsimp [S]; nlinarith [sq_nonneg (A-1)]
  have hs : 0 ≤ S := zero_le_one.trans Sone
  have hAc : A*c ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left Sone (mul_nonneg hA₀ hc.le)
    simpa only [mul_one,S] using h.trans hsmall
  have hAB : A*B ≤ δ⁻¹ := by
    calc
      _ ≤ A*(c/δ) := mul_le_mul_of_nonneg_left hhi hA₀
      _ = (A*c)*δ⁻¹ := by ring
      _ ≤ δ⁻¹ := by simpa using mul_le_mul_of_nonneg_right hAc (inv_nonneg.mpr hδ.le)
  have scalar (r : ℕ) : S*(A*B)^r ≤ C₀*δ^(-(r:ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul hCsup (pow_le_pow_left₀ (by positivity) hAB r) (by positivity) (hs.trans hCsup)
  have point (r : ℕ) (hr : r ≤ 2) (t : ℝ) :
      |((⇑Polynomial.derivative)^[r] q).eval t| ≤ S*(A*B)^r*(w t)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (hw t)).mpr (hd r hr t)
  have mass : (∫ t, q.eval t*w t) ≤ C₀*δ := by
    calc
      _ ≤ 4*A/B := hm
      _ ≤ 4*A/(c/(2*δ)) := by exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = (8*A/c)*δ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCmass hδ.le
  have localD (t : ℝ) (ht : |t| ≤ δ) : |q.derivative.eval t| ≤ (S*(A*B))*2 := by
    refine (show |q.derivative.eval t| ≤ (S*(A*B))*(w t)⁻¹ by
      simpa only [Function.iterate_one, pow_one] using point 1 (by decide) t).trans ?_
    exact mul_le_mul_of_nonneg_left (hinv t ht) (by positivity)
  have cB : δ * B ≤ c := by
    simpa [mul_comm] using (le_div_iff₀ hδ).mp hhi
  have localCap : δ*((S*(A*B))*2) ≤ 3 := by
    calc
      _ = (δ*B)*(2*A*S) := by ring
      _ ≤ c*(2*A*S) := mul_le_mul_of_nonneg_right cB (by positivity)
      _ ≤ 3 := by dsimp [S]; nlinarith [hsmall]
  refine ⟨q,hp,heven,hn,fun t ht => one_le_eval_of_derivative_bound q h0 localD localCap ht,
    mass, ?_, hdeg⟩
  intro r hr t
  exact (point r hr t).trans (mul_le_mul_of_nonneg_right (scalar r) (by positivity [hw t]))

end LCMajorant

end

section -- MajorantFromEstimates


open Polynomial MeasureTheory

namespace LCMajorant

theorem majorant_if_weighted_estimates (A : ℝ) (hA : 1 ≤ A)
    (laplace : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ N : ℕ, 2 ≤ N → Even N →
      WeightedEstimates (fun t => Real.exp (-a * |t|)) N
        (a * Real.log ((N : ℝ)+2)) A)
    (gaussian : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ N : ℕ, 2 ≤ N → Even N →
      WeightedEstimates (fun t => Real.exp (-a * t^2)) N
        (Real.sqrt (a * ((N : ℝ)+1))) A) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * |t|) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * |t|))⁻¹) ∧
        (q.natDegree : ℝ) ≤ Real.exp (C / (a * δ))) ∧
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2)) := by

  let S : ℝ := 4*A^2
  have Ap : 0 < A := by linarith
  have Sp : 0 < S := by dsimp [S]; positivity
  let c : ℝ := 1/(A*S)
  have cp : 0 < c := by dsimp [c]; positivity
  have small : A*c*S ≤ 1 := by
    have eq : A*c*S = (A*S)*c := by ring
    rw [eq, show c = (A*S)⁻¹ by simp [c], mul_inv_cancel₀ (mul_pos Ap Sp).ne']
  let C₀ : ℝ := 8*A/c + S + 2*c + 2*c^2
  have mC : 8*A/c ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ 2*c by positivity,show 0 ≤ 2*c^2 by positivity]
  have sC : S ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ 8*A/c by positivity,show 0 ≤ 2*c by positivity,show 0 ≤ 2*c^2 by positivity]
  have lC : 2*c ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ 8*A/c by positivity,show 0 ≤ 2*c^2 by positivity]
  have gC : 2*c^2 ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ 8*A/c by positivity,show 0 ≤ 2*c by positivity]
  refine ⟨C₀, Sp.trans_le sC, min (c/4) (1/2), lt_min (by positivity) (by norm_num), ?_⟩
  intro a ha ha1 δ hδ hs
  have δscale : 4*δ ≤ c := by linarith [(lt_min_iff.mp hs).1]
  have δhalf := (lt_min_iff.mp hs).2.le
  constructor
  · obtain ⟨N,hN,even,lo,hi,deg⟩ := MajorantScale.laplace_select a δ c ha ha1 hδ δscale
    obtain ⟨q,hp,he,hn,hwindow,hm,hderiv,hdeg⟩ :=
      scaled_square _ N hA cp hδ lo hi small mC sC (fun _ => Real.exp_pos _)
        (fun _ ht => laplace_weight_inv_le_two ha ha1 δhalf ht) (laplace a ha ha1 N hN even)
    refine ⟨q,hp,he,hn,hwindow,hm,hderiv,?_⟩
    have bound : (q.natDegree : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hdeg
    exact bound.trans (deg.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right lC (by positivity))))
  · obtain ⟨N,hN,even,lo,hi,deg⟩ := MajorantScale.gaussian_select a δ c ha ha1 hδ δscale
    obtain ⟨q,hp,he,hn,hwindow,hm,hderiv,hdeg⟩ :=
      scaled_square _ N hA cp hδ lo hi small mC sC (fun _ => Real.exp_pos _)
        (fun _ ht => gaussian_weight_inv_le_two ha ha1 δhalf ht) (gaussian a ha ha1 N hN even)
    refine ⟨q,hp,he,hn,hwindow,hm,hderiv,?_⟩
    have bound : (q.natDegree : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hdeg
    exact bound.trans (deg.trans (div_le_div_of_nonneg_right gC (by positivity)))

#print axioms majorant_if_weighted_estimates
end LCMajorant

end

section -- WeightScaling


open Polynomial MeasureTheory

namespace LCMajorant

private noncomputable def dilatePolynomial (c : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (C c * X)

private theorem eval_dilatePolynomial (c t : ℝ) (P : Polynomial ℝ) :
    (dilatePolynomial c P).eval t = P.eval (c * t) := by
  simp [dilatePolynomial, eval_comp]

private theorem natDegree_dilatePolynomial_le (c : ℝ) (hc : c ≠ 0) (P : Polynomial ℝ) :
    (dilatePolynomial c P).natDegree ≤ P.natDegree := by
  calc
    (dilatePolynomial c P).natDegree ≤ P.natDegree * (C c * X).natDegree :=
      natDegree_comp_le
    _ = P.natDegree := by rw [natDegree_C_mul_X c hc, mul_one]

private theorem eval_derivative_dilatePolynomial (c t : ℝ) (P : Polynomial ℝ) :
    (dilatePolynomial c P).derivative.eval t = c * P.derivative.eval (c * t) := by
  simp [dilatePolynomial, derivative_comp, eval_comp]

/-- A positive dilation of the weight rescales its polynomial estimate parameter by the
same factor, while preserving the degree and estimate constant. -/
theorem WeightedEstimates.dilate {w : ℝ → ℝ} {N : ℕ} {B A c : ℝ}
    (h : WeightedEstimates w N B A) (hc : 0 < c) :
    WeightedEstimates (fun t => w (c * t)) N (c * B) A := by
  have hcInv : 0 < c⁻¹ := inv_pos.mpr hc
  have cancelLeft (t : ℝ) : c⁻¹ * (c * t) = t := inv_mul_cancel_left₀ hc.ne' t
  have cancelRight (t : ℝ) : c * (c⁻¹ * t) = t := mul_inv_cancel_left₀ hc.ne' t
  constructor
  · obtain ⟨P, hdeg, hzero, heven, hmass⟩ := h.seed
    refine ⟨dilatePolynomial c P, (natDegree_dilatePolynomial_le c hc.ne' P).trans hdeg,
      ?_, ?_, ?_⟩
    · simpa only [eval_dilatePolynomial, mul_zero] using hzero
    · intro t
      simpa only [eval_dilatePolynomial, mul_neg] using heven (c * t)
    · simp only [eval_dilatePolynomial]
      calc
        (∫ t, P.eval (c * t) ^ 2 * w (c * t)) =
            c⁻¹ * ∫ s, P.eval s ^ 2 * w s := by
          simpa only [abs_of_pos hcInv, smul_eq_mul] using
            (Measure.integral_comp_mul_left (fun s : ℝ => P.eval s ^ 2 * w s) c)
        _ ≤ c⁻¹ * (A / B) := mul_le_mul_of_nonneg_left hmass hcInv.le
        _ = A / (c * B) := by simp only [div_eq_mul_inv, mul_inv]; ring
  · intro P hdeg t
    let Q := dilatePolynomial c⁻¹ P
    have hQdeg := (natDegree_dilatePolynomial_le c⁻¹ hcInv.ne' P).trans hdeg
    have hQmass :
        (∫ s, Q.eval s ^ 2 * w s) = c * ∫ s, P.eval s ^ 2 * w (c * s) := by
      simpa only [Q, eval_dilatePolynomial, cancelRight, abs_of_pos hc, smul_eq_mul] using
        (Measure.integral_comp_inv_mul_left (fun s : ℝ => P.eval s ^ 2 * w (c * s)) c)
    have heval := h.evaluation Q hQdeg (c * t)
    rw [hQmass] at heval
    simp only [Q, eval_dilatePolynomial, cancelLeft] at heval
    exact heval.trans_eq (by ring)
  · intro R hdeg M hM t
    let Q := dilatePolynomial c⁻¹ R
    have hQdeg := (natDegree_dilatePolynomial_le c⁻¹ hcInv.ne' R).trans hdeg
    have hQM (s : ℝ) : |Q.eval s| * w s ≤ M := by
      simpa only [Q, eval_dilatePolynomial, cancelRight] using hM (c⁻¹ * s)
    have hderiv := h.derivative Q hQdeg M hQM (c * t)
    simp only [Q, eval_derivative_dilatePolynomial, cancelLeft, abs_mul, abs_of_pos hcInv,
      mul_assoc] at hderiv
    calc
      |R.derivative.eval t| * w (c * t) = c * (c⁻¹ * (|R.derivative.eval t| * w (c * t))) :=
        (cancelRight _).symm
      _ ≤ c * (A * (B * M)) := mul_le_mul_of_nonneg_left hderiv hc.le
      _ = A * (c * B) * M := by ring

#print axioms WeightedEstimates.dilate

end LCMajorant

end

section -- MajorantIfLaplace


open Polynomial MeasureTheory

namespace LCMajorant

theorem majorant_if_laplace (A : ℝ) (hA : 1 ≤ A)
    (laplace : ∀ N : ℕ, 2 ≤ N → Even N →
      WeightedEstimates (fun t => Real.exp (-|t|)) N (Real.log ((N : ℝ) + 2)) A)
    (gaussian :
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2))) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * |t|) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * |t|))⁻¹) ∧
        (q.natDegree : ℝ) ≤ Real.exp (C / (a * δ))) ∧
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2)) := by
  obtain ⟨Cg, hg, δg, hδg, gaussian⟩ := gaussian
  let S : ℝ := 4*A^2
  have Ap : 0 < A := by linarith
  have Sp : 0 < S := by dsimp [S]; positivity
  let c : ℝ := 1/(A*S)
  have cp : 0 < c := by dsimp [c]; positivity
  have small : A*c*S ≤ 1 := by
    have eq : A*c*S = (A*S)*c := by ring
    rw [eq, show c = (A*S)⁻¹ by simp [c], mul_inv_cancel₀ (mul_pos Ap Sp).ne']
  let C₀ : ℝ := 8*A/c + S + 2*c + Cg
  have mC : 8*A/c ≤ C₀ := by
    dsimp [C₀]; linarith [show 0 ≤ 2*c by positivity]
  have sC : S ≤ C₀ := by
    dsimp [C₀]; linarith [show 0 ≤ 8*A/c by positivity, show 0 ≤ 2*c by positivity]
  have lC : 2*c ≤ C₀ := by
    dsimp [C₀]; linarith [show 0 ≤ 8*A/c by positivity]
  have gC : Cg ≤ C₀ := by
    dsimp [C₀]; linarith [show 0 ≤ 8*A/c by positivity, show 0 ≤ 2*c by positivity]
  refine ⟨C₀, Sp.trans_le sC, min (min (c/4) (1/2)) δg,
    lt_min (lt_min (by positivity) (by norm_num)) hδg, ?_⟩
  intro a ha ha1 δ hδ hs
  have hl := lt_min_iff.mp (lt_min_iff.mp hs).1
  have δscale : 4*δ ≤ c := by linarith [hl.1]
  have δhalf := hl.2.le
  constructor
  · obtain ⟨N,hN,even,lo,hi,deg⟩ := MajorantScale.laplace_select a δ c ha ha1 hδ δscale
    have h := (laplace N hN even).dilate ha
    have hweight : (fun t : ℝ => Real.exp (-|a * t|)) = fun t => Real.exp (-a * |t|) := by
      funext t
      rw [abs_mul, abs_of_pos ha, neg_mul]
    rw [hweight] at h
    obtain ⟨q,hp,he,hn,hwindow,hm,hderiv,hdeg⟩ :=
      scaled_square _ N hA cp hδ lo hi small mC sC (fun _ => Real.exp_pos _)
        (fun _ ht => laplace_weight_inv_le_two ha ha1 δhalf ht) h
    refine ⟨q,hp,he,hn,hwindow,hm,hderiv,?_⟩
    have bound : (q.natDegree : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hdeg
    exact bound.trans (deg.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right lC (by positivity))))
  · obtain ⟨q,hp,he,hn,hwindow,hm,hderiv,hdeg⟩ :=
      gaussian a ha ha1 δ hδ (lt_min_iff.mp hs).2
    refine ⟨q,hp,he,hn,hwindow,hm.trans (mul_le_mul_of_nonneg_right gC hδ.le),?_,?_⟩
    · intro r hr t
      exact (hderiv r hr t).trans (by gcongr <;> positivity)
    · exact hdeg.trans (div_le_div_of_nonneg_right gC (by positivity))

#print axioms majorant_if_laplace
end LCMajorant

end

section -- ChebWeight


open MeasureTheory Polynomial Real Set

namespace LCoeff

private theorem integrable_abs_power_weight (n p : ℕ) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * |x| ^ p)) := by
  have hnR : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow hnR hpR ha
  have hright : IntegrableOn (fun x : ℝ => |x| ^ n * Real.exp (-a * |x| ^ p)) (Set.Ioi 0) := by
    apply hbase.congr_fun _ measurableSet_Ioi
    intro x hx
    simp [Real.rpow_natCast, abs_of_pos (Set.mem_Ioi.mp hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hright⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using hright

theorem integrable_poly_ABSpower_weight (q : Polynomial ℝ) (p : ℕ) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => q.eval x * Real.exp (-a * |x| ^ p)) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
      have h := hq.add hr
      change Integrable (fun x : ℝ => q.eval x * Real.exp (-a * |x| ^ p) +
                                     r.eval x * Real.exp (-a * |x| ^ p)) at h
      simpa only [eval_add, add_mul] using h
  | monomial n c =>
      have h := (integrable_abs_power_weight n p hp ha).const_mul |c|
      have hcont : Continuous fun x : ℝ => (monomial n c).eval x * Real.exp (-a * |x| ^ p) := by fun_prop
      refine h.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with x
      simp [Real.norm_eq_abs, eval_monomial, abs_of_nonneg (Real.exp_nonneg _), mul_assoc]

theorem unit_interval_mass_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (w : ℝ → ℝ)
    (hw : (w = fun t => Real.exp (-a * |t|)) ∨ (w = fun t => Real.exp (-a * t ^ 2)))
    (q : Polynomial ℝ) (hq : ∀ t, 0 ≤ q.eval t) (hmass : (∫ t, q.eval t * w t) ≤ 1) :
    (∫ t in (-1 : ℝ)..1, q.eval t) ≤ Real.exp 1 := by
  have hwint : Integrable (fun t => q.eval t * w t) := by
    rcases hw with rfl | rfl
    · simpa only [pow_one] using integrable_poly_ABSpower_weight q 1 (by omega) ha
    · simpa only [sq_abs] using integrable_poly_ABSpower_weight q 2 (by omega) ha
  have hwpos (t : ℝ) : 0 ≤ w t := by
    rcases hw with rfl | rfl <;> exact Real.exp_nonneg _
  have hlow (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Real.exp (-1) ≤ w t := by
    have hab : |t| ≤ 1 := abs_le.mpr ht
    have hsq : t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 + |t| by positivity)]
    rcases hw with rfl | rfl
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (abs_nonneg t)]
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg t)]
  have hconst : IntervalIntegrable (fun t : ℝ => Real.exp (-1) * q.eval t) volume (-1) 1 :=
    (continuous_const.mul q.continuous).intervalIntegrable _ _
  have hle : (∫ t in (-1 : ℝ)..1, Real.exp (-1) * q.eval t) ≤
      ∫ t in (-1 : ℝ)..1, q.eval t * w t :=
    intervalIntegral.integral_mono_on (by norm_num) hconst hwint.intervalIntegrable
      (fun t ht => by
        rw [mul_comm (Real.exp (-1))]
        exact mul_le_mul_of_nonneg_left (hlow t ht) (hq t))
  have htotal : (∫ t in (-1 : ℝ)..1, q.eval t * w t) ≤ ∫ t, q.eval t * w t := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral hwint (Filter.Eventually.of_forall
      (fun t => mul_nonneg (hq t) (hwpos t)))
  have hscaled := hle.trans (htotal.trans hmass)
  rw [intervalIntegral.integral_const_mul] at hscaled
  calc
    _ = Real.exp 1 * (Real.exp (-1) * ∫ t in (-1 : ℝ)..1, q.eval t) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp 1 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscaled (Real.exp_nonneg 1)

#print axioms unit_interval_mass_le
end LCoeff

end

section -- LaplaceDerivative


open Polynomial

namespace LCLaplace

noncomputable def weight (x : ℝ) : ℝ := Real.exp (-|x|)

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

@[simp] theorem weight_neg (x : ℝ) : weight (-x) = weight x := by simp [weight]

theorem weight_pos (x : ℝ) : 0 < weight x := Real.exp_pos _

theorem weight_mul_le (x y : ℝ) : weight x * weight y ≤ weight (x + y) := by
  rw [weight, weight, weight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [abs_add_le x y]

/-- Pointwise form of the weighted uniform norm bound, with no completeness assumption. -/
def WeightedBound (R : Polynomial ℝ) (M : ℝ) : Prop :=
  ∀ x, |R.eval x| * weight x ≤ M

/-- Translation converts a derivative bound at zero into the entire weighted bound. -/
theorem derivative_global_iff_origin (n : ℕ) (K : ℝ) :
    (∀ R : Polynomial ℝ, R.natDegree ≤ n → ∀ M : ℝ,
      WeightedBound R M → WeightedBound R.derivative (K * M)) ↔
    (∀ R : Polynomial ℝ, R.natDegree ≤ n → ∀ M : ℝ,
      WeightedBound R M → |R.derivative.eval 0| ≤ K * M) := by
  constructor
  · intro global R hR M hM
    have h := global R hR M hM 0
    simpa using h
  · intro origin R hR M hM x
    let shifted := C (weight x) * R.comp (X + C x)
    have hdeg : shifted.natDegree ≤ n := by
      calc
        _ ≤ (C (weight x)).natDegree + (R.comp (X + C x)).natDegree :=
          natDegree_mul_le
        _ = (R.comp (X + C x)).natDegree := by simp
        _ ≤ R.natDegree * (X + C x).natDegree := natDegree_comp_le
        _ ≤ n := by simpa using hR
    have hbound : WeightedBound shifted M := by
      intro y
      have heval : shifted.eval y = weight x * R.eval (x + y) := by
        simp [shifted, eval_comp, add_comm]
      calc
        _ = |R.eval (x+y)| * (weight x * weight y) := by
          rw [heval, abs_mul, abs_of_pos (weight_pos x)]
          ring
        _ ≤ |R.eval (x+y)| * weight (x+y) :=
          mul_le_mul_of_nonneg_left (weight_mul_le x y) (abs_nonneg _)
        _ ≤ M := hM _
    have hderiv : shifted.derivative.eval 0 = weight x * R.derivative.eval x := by
      simp [shifted, derivative_mul, derivative_comp, eval_comp]
    have h := origin shifted hdeg M hbound
    rwa [hderiv, abs_mul, abs_of_pos (weight_pos x), mul_comm] at h

noncomputable def oddPart (R : Polynomial ℝ) : Polynomial ℝ :=
  C (1/2) * (R - R.comp (-X))

theorem oddPart_eval (R : Polynomial ℝ) (x : ℝ) :
    (oddPart R).eval x = (R.eval x - R.eval (-x)) / 2 := by
  simp [oddPart, eval_comp]
  ring

theorem oddPart_degree (R : Polynomial ℝ) : (oddPart R).natDegree ≤ R.natDegree := by
  have hcomp : (R.comp (-X)).natDegree ≤ R.natDegree := by
    calc
      _ ≤ R.natDegree * (-X : Polynomial ℝ).natDegree := natDegree_comp_le
      _ = _ := by simp
  calc
    _ ≤ (C (1/2) : Polynomial ℝ).natDegree + (R - R.comp (-X)).natDegree :=
      natDegree_mul_le
    _ = (R - R.comp (-X)).natDegree := by simp
    _ ≤ max R.natDegree (R.comp (-X)).natDegree := natDegree_sub_le _ _
    _ ≤ _ := max_le le_rfl hcomp

theorem oddPart_odd (R : Polynomial ℝ) (x : ℝ) :
    (oddPart R).eval (-x) = -(oddPart R).eval x := by
  rw [oddPart_eval, oddPart_eval, neg_neg]
  ring

theorem oddPart_bound (R : Polynomial ℝ) (M : ℝ) (hR : WeightedBound R M) :
    WeightedBound (oddPart R) M := by
  intro x
  have h₁ := hR x
  have h₂ := hR (-x)
  rw [weight_neg] at h₂
  have hs : |R.eval x - R.eval (-x)| ≤ |R.eval x| + |R.eval (-x)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (R.eval x) (-(R.eval (-x)))
  have h := mul_le_mul_of_nonneg_right hs (weight_pos x).le
  rw [add_mul] at h
  rw [oddPart_eval, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem oddPart_derivative_zero (R : Polynomial ℝ) :
    (oddPart R).derivative.eval 0 = R.derivative.eval 0 := by
  simp [oddPart, derivative_mul, derivative_comp, eval_comp]
  ring

/-- It suffices to prove the Laplace origin estimate for odd polynomials. -/
theorem derivative_global_of_odd_origin (n : ℕ) (K : ℝ)
    (origin : ∀ R : Polynomial ℝ, R.natDegree ≤ n →
      (∀ x, R.eval (-x) = - R.eval x) → ∀ M : ℝ,
      WeightedBound R M → |R.derivative.eval 0| ≤ K * M) :
    ∀ R : Polynomial ℝ, R.natDegree ≤ n → ∀ M : ℝ,
      WeightedBound R M → WeightedBound R.derivative (K * M) := by
  apply (derivative_global_iff_origin n K).mpr
  intro R hdeg M hbound
  have h := origin (oddPart R) ((oddPart_degree R).trans hdeg) (oddPart_odd R) M
    (oddPart_bound R M hbound)
  simpa only [oddPart_derivative_zero] using h

#print axioms derivative_global_of_odd_origin
end LCLaplace

end

section -- LaplaceCutoff


open Polynomial
open Polynomial.Chebyshev

namespace LCLaplace

noncomputable def cutoffArgument (L s : ℝ) : Polynomial ℝ :=
  C (1 + 2 * s^2 / (L^2 - s^2)) - C (2 / (L^2 - s^2)) * X^2

@[simp] theorem cutoffArgument_eval (L s x : ℝ) :
    (cutoffArgument L s).eval x = 1 + 2 * (s^2 - x^2) / (L^2 - s^2) := by
  simp [cutoffArgument]
  ring

theorem cutoffArgument_degree (L s : ℝ) : (cutoffArgument L s).natDegree ≤ 2 := by
  calc
    _ ≤ max (C (1 + 2 * s^2 / (L^2 - s^2)) : Polynomial ℝ).natDegree
          (C (2 / (L^2 - s^2)) * X^2 : Polynomial ℝ).natDegree := natDegree_sub_le _ _
    _ ≤ _ := by
      apply max_le
      · simp
      · exact natDegree_mul_le.trans (by simp)

noncomputable def cutoffFactor (L : ℕ) (s : ℝ) : Polynomial ℝ :=
  let F := (T ℝ (2*(L : ℤ))).comp (cutoffArgument L s)
  C (F.eval 0)⁻¹ * F

theorem cutoffFactor_eval (L : ℕ) (s x : ℝ) :
    (cutoffFactor L s).eval x =
      ((T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0))⁻¹ *
        (T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval x) := by
  simp only [cutoffFactor, eval_comp, eval_mul, eval_C]

theorem cutoffFactor_degree (L : ℕ) (s : ℝ) :
    (cutoffFactor L s).natDegree ≤ 4*L := by
  let F := (T ℝ (2*(L : ℤ))).comp (cutoffArgument L s)
  calc
    _ ≤ (C (F.eval 0)⁻¹).natDegree + F.natDegree := natDegree_mul_le
    _ = F.natDegree := by simp
    _ ≤ (T ℝ (2*(L : ℤ))).natDegree * (cutoffArgument L s).natDegree := natDegree_comp_le
    _ ≤ 4*L := by
      have hcast : (2*(L : ℤ)) = ((2*L : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, natDegree_T, Int.natAbs_natCast]
      calc
        _ ≤ 2*L*2 := Nat.mul_le_mul_left _ (cutoffArgument_degree _ _)
        _ = _ := by omega

theorem cutoff_denominator (L s : ℝ) (hs : 0 ≤ s) (hsL : s < L) :
    0 < L^2 - s^2 := by
  nlinarith [mul_pos (sub_pos.mpr hsL) (show 0 < L+s by linarith)]

theorem cutoff_at_origin_exp_bound (L : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsL : s < L) :
    Real.exp (2*s) / 2 ≤ (T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0) := by
  let u : ℝ := ((L : ℝ)+s)/((L : ℝ)-s)
  have hL : (0 : ℝ) < L := hs.trans_lt hsL
  have hminus : 0 < (L : ℝ)-s := sub_pos.mpr hsL
  have hplus : 0 < (L : ℝ)+s := by linarith
  have hu : 0 < u := div_pos hplus hminus
  have earg : (cutoffArgument L s).eval 0 = Real.cosh (Real.log u) := by
    rw [cutoffArgument_eval, Real.cosh_eq, Real.exp_neg, Real.exp_log hu]
    dsimp [u]
    field_simp [hplus.ne', hminus.ne', (cutoff_denominator (L : ℝ) s hs hsL).ne']
    <;> ring
  have hlow : s/(L : ℝ) ≤ Real.log u := by
    apply le_trans ?_ (Real.one_sub_inv_le_log_of_pos hu)
    have hfrac : 1-u⁻¹ = 2*s/((L : ℝ)+s) := by
      dsimp [u]
      field_simp [hplus.ne',hminus.ne']
      <;> ring
    rw [hfrac]
    apply (div_le_div_iff₀ hL hplus).2
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hsL.le)]
  have hlog : 2*s ≤ (2*(L : ℝ))*Real.log u := by
    have hsL' := (div_le_iff₀ hL).mp hlow
    nlinarith
  rw [earg, T_real_cosh, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Real.cosh_eq]
  have h := Real.exp_le_exp.mpr hlog
  linarith [Real.exp_pos (-(2*(L : ℝ)*Real.log u))]

theorem cutoffFactor_one (L : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsL : s < L) :
    (cutoffFactor L s).eval 0 = 1 := by
  have hp := cutoff_at_origin_exp_bound L s hs hsL
  have hn : ((T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0)) ≠ 0 := by
    exact (lt_of_lt_of_le (by positivity) hp).ne'
  rw [cutoffFactor_eval, inv_mul_cancel₀ hn]

theorem cutoffFactor_derivative_zero (L : ℕ) (s : ℝ) :
    (cutoffFactor L s).derivative.eval 0 = 0 := by
  simp [cutoffFactor, cutoffArgument, derivative_mul, derivative_comp, derivative_sub,
    derivative_pow, eval_comp]

theorem cutoffArgument_bounds {L s x : ℝ} (hs : 0 ≤ s) (hsL : s < L) (hx : |x| ≤ L) :
    -1 ≤ (cutoffArgument L s).eval x ∧
      (cutoffArgument L s).eval x ≤ (cutoffArgument L s).eval 0 := by
  have hden := cutoff_denominator L s hs hsL
  have hx2 : x^2 ≤ L^2 := by
    have h := mul_self_le_mul_self (abs_nonneg x) hx
    simpa only [← sq, sq_abs] using h
  simp only [cutoffArgument_eval, zero_pow (by decide : 2 ≠ 0), sub_zero]
  constructor
  · suffices -2 ≤ 2 * (s ^ 2 - x ^ 2) / (L ^ 2 - s ^ 2) by linarith
    apply (le_div_iff₀ hden).2
    linarith
  · have hquot : 2*(s^2-x^2)/(L^2-s^2) ≤ 2*s^2/(L^2-s^2) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) hden.le
    linarith

theorem cutoffArgument_inside {L s x : ℝ} (hs : 0 ≤ s) (hsL : s < L)
    (hx : |x| ≤ L) (hxs : s ≤ |x|) :
    |(cutoffArgument L s).eval x| ≤ 1 := by
  have hden := cutoff_denominator L s hs hsL
  have hx2 : s^2 ≤ x^2 := by
    have h := mul_self_le_mul_self hs hxs
    simpa only [← sq, sq_abs] using h
  apply abs_le.mpr
  refine ⟨(cutoffArgument_bounds hs hsL hx).1, ?_⟩
  rw [cutoffArgument_eval]
  have h : 2*(s^2-x^2)/(L^2-s^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  linarith

theorem cutoffFactor_short {L : ℕ} {s x : ℝ} (hs : 0 ≤ s) (hsL : s < L)
    (hx : |x| ≤ L) (hxs : s ≤ |x|) :
    |(cutoffFactor L s).eval x| ≤ 2*Real.exp (-2*s) := by
  let V := (T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0)
  have hV : Real.exp (2*s)/2 ≤ V := cutoff_at_origin_exp_bound L s hs hsL
  have hVp : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hb := abs_eval_T_real_le_one (2*(L : ℤ)) (cutoffArgument_inside hs hsL hx hxs)
  rw [cutoffFactor_eval]
  change |V⁻¹ * _| ≤ _
  rw [abs_mul, abs_inv, abs_of_pos hVp]
  calc
    _ ≤ V⁻¹ * 1 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hVp.le)
    _ = V⁻¹ := mul_one _
    _ ≤ (Real.exp (2*s)/2)⁻¹ := inv_anti₀ (by positivity) hV
    _ = _ := by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; ring_nf

theorem cutoffFactor_bounded {L : ℕ} {s x : ℝ} (hs : 0 ≤ s) (hsL : s < L)
    (hx : |x| ≤ L) :
    |(cutoffFactor L s).eval x| ≤ 1 := by
  let a := (cutoffArgument L s).eval x
  let b := (cutoffArgument L s).eval 0
  let V := (T ℝ (2*(L : ℤ))).eval b
  have bounds : -1 ≤ a ∧ a ≤ b := cutoffArgument_bounds hs hsL hx
  have hB : 1 ≤ b := by
    dsimp [b]
    rw [cutoffArgument_eval]
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
    have h : 0 ≤ 2*s^2 / ((L : ℝ)^2-s^2) :=
      div_nonneg (by positivity) (cutoff_denominator _ _ hs hsL).le
    linarith
  have hV : 1 ≤ V := one_le_eval_T_real _ hB
  have hVp : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hA : |(T ℝ (2*(L : ℤ))).eval a| ≤ V := by
    by_cases ha : a ≤ 1
    · exact (abs_eval_T_real_le_one _ (abs_le.mpr ⟨bounds.1,ha⟩)).trans hV
    · have hapos : 1 ≤ a := le_of_lt (lt_of_not_ge ha)
      rw [abs_of_nonneg ((one_le_eval_T_real (2*(L : ℤ)) hapos).trans' zero_le_one)]
      change (T ℝ (2*(L : ℤ))).eval a ≤ (T ℝ (2*(L : ℤ))).eval b
      rw [← Real.cosh_arcosh hapos, ← Real.cosh_arcosh hB, T_real_cosh, T_real_cosh]
      have hscale : 0 ≤ ((2*(L : ℤ) : ℤ) : ℝ) := by positivity
      have hleft := mul_nonneg hscale (Real.arcosh_nonneg hapos)
      have hright := mul_nonneg hscale (Real.arcosh_nonneg hB)
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg hleft, abs_of_nonneg hright]
      exact mul_le_mul_of_nonneg_left
        ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr bounds.2) hscale
  rw [cutoffFactor_eval]
  change |V⁻¹ * _| ≤ _
  rw [abs_mul, abs_inv, abs_of_pos hVp]
  exact (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hVp.le)).trans_eq
    (inv_mul_cancel₀ hVp.ne')

#print axioms cutoffFactor_short
#print axioms cutoffFactor_bounded
#print axioms cutoffFactor_derivative_zero
end LCLaplace

end

section -- LaplaceDyadic


open Polynomial
open scoped BigOperators

namespace LCLaplace

theorem dyadic_cover (k : ℕ) (hk : 0 < k) (y : ℝ) (hy : 1 ≤ y)
    (hle : y ≤ (2 : ℝ)^k) :
    ∃ j : ℕ, j < k ∧ (2 : ℝ)^j ≤ y ∧ y ≤ 2*(2 : ℝ)^j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : y ≤ (2 : ℝ)^k
    · by_cases hk' : 0 < k
      · obtain ⟨j, hj, h₁, h₂⟩ := ih hk' h
        exact ⟨j, by omega, h₁, h₂⟩
      · have : k = 0 := by omega
        subst k
        exact ⟨0, Nat.zero_lt_one, by simpa using hy, by simp_all⟩
    · refine ⟨k, by omega, le_of_lt (lt_of_not_ge h), ?_⟩
      simpa only [pow_succ, mul_comm] using hle

noncomputable def dyadicCutoff (k : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range k, cutoffFactor (2^k) ((2 : ℝ)^j)

theorem dyadicCutoff_degree (k : ℕ) : (dyadicCutoff k).natDegree ≤ 4 * 2^k * k := by
  unfold dyadicCutoff
  calc
    _ ≤ ∑ j ∈ Finset.range k, (cutoffFactor (2^k) ((2:ℝ)^j)).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, 4*2^k := Finset.sum_le_sum (fun _ _ => cutoffFactor_degree _ _)
    _ = _ := by simp [Nat.mul_comm]

theorem dyadic_scale_less {j k : ℕ} (hj : j < k) :
    (2 : ℝ)^j < ((2^k : ℕ) : ℝ) := by
  push_cast
  gcongr
  norm_num

theorem dyadicCutoff_one (k : ℕ) : (dyadicCutoff k).eval 0 = 1 := by
  unfold dyadicCutoff
  rw [eval_prod]
  refine Finset.prod_eq_one (fun j hj => ?_)
  exact cutoffFactor_one _ _ (by positivity) (dyadic_scale_less (Finset.mem_range.mp hj))

theorem dyadicCutoff_even (k : ℕ) (x : ℝ) : (dyadicCutoff k).eval (-x) = (dyadicCutoff k).eval x := by
  simp only [dyadicCutoff, eval_prod, cutoffFactor_eval, cutoffArgument_eval, neg_sq]

theorem eval_derivative_zero_of_even (P : Polynomial ℝ)
    (heven : ∀ x, P.eval (-x) = P.eval x) : P.derivative.eval 0 = 0 := by
  have eq : P.comp (-X) = P := by
    apply Polynomial.funext
    intro x
    simpa [eval_comp] using heven x
  have hd := congrArg (fun Q : Polynomial ℝ => Q.derivative.eval 0) eq
  simp [derivative_comp, eval_comp] at hd
  linarith

theorem dyadicCutoff_derivative_zero (k : ℕ) : (dyadicCutoff k).derivative.eval 0 = 0 :=
  eval_derivative_zero_of_even _ (dyadicCutoff_even k)

/-- Normalized even cutoff with uniform Laplace decay on a bounded interval. -/
theorem dyadicCutoff_decay {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : |x| ≤ ((2^k : ℕ) : ℝ)) :
    |(dyadicCutoff k).eval x| ≤ 3*Real.exp (-|x|) := by
  let f := fun j => |(cutoffFactor (2^k) ((2:ℝ)^j)).eval x|
  have heq : |(dyadicCutoff k).eval x| = ∏ j ∈ Finset.range k, f j := by
    simp only [dyadicCutoff, eval_prod, Finset.abs_prod, f]
  have hf0 : ∀ j ∈ Finset.range k, 0 ≤ f j := fun _ _ => abs_nonneg _
  have hf1 (j : ℕ) (hj : j ∈ Finset.range k) : f j ≤ 1 :=
    cutoffFactor_bounded (by positivity) (dyadic_scale_less (Finset.mem_range.mp hj)) hx
  rw [heq]
  by_cases hx1 : 1 ≤ |x|
  · have hxr : |x| ≤ (2 : ℝ)^k := by simpa using hx
    obtain ⟨j,hj,lo,up⟩ := dyadic_cover k hk |x| hx1 hxr
    have hm : j ∈ Finset.range k := Finset.mem_range.mpr hj
    calc
      _ ≤ ∏ i ∈ ({j} : Finset ℕ), f i :=
        Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.mpr hm) hf0
          (fun i hi _ => hf1 i hi)
      _ = f j := Finset.prod_singleton _ _
      _ ≤ 2*Real.exp (-2*(2:ℝ)^j) :=
        cutoffFactor_short (by positivity) (dyadic_scale_less hj) hx lo
      _ ≤ 2*Real.exp (-|x|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by gcongr; norm_num
  · have hxlo : |x| ≤ 1 := le_of_lt (lt_of_not_ge hx1)
    have he : Real.exp |x| ≤ 3 := (Real.exp_le_exp.mpr hxlo).trans Real.exp_one_lt_three.le
    calc
      _ ≤ 1 := Finset.prod_le_one hf0 hf1
      _ ≤ _ := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        apply (le_div_iff₀ (Real.exp_pos _)).mpr
        simpa using he

#print axioms dyadicCutoff_degree
#print axioms dyadicCutoff_decay
#print axioms dyadicCutoff_derivative_zero
end LCLaplace

end

section -- LaplaceRate


open Polynomial

namespace LCLaplace

/-- A universal constant for the degree-logarithmic Laplace weighted derivative estimate. -/
noncomputable def derivativeConstant : ℝ := 108 * Real.exp 1 / Real.log 2

theorem derivativeConstant_pos : 0 < derivativeConstant := by
  unfold derivativeConstant
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem derivativeConstant_one_le : 1 ≤ derivativeConstant := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [derivativeConstant, le_div_iff₀ hlog, one_mul]
  linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
    Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]

private theorem dyadic_log_bound (N : ℕ) (hN : 2 ≤ N) :
    (((2*N).log2+1 : ℕ) : ℝ) ≤ 3 * Real.log ((N:ℝ)+2) / Real.log 2 := by
  have hnp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set m := 2*N with hm
  have hpowN : 2^m.log2 ≤ m := Nat.log2_self_le (by omega)
  have hpowR : (2 : ℝ)^m.log2 ≤ (m:ℝ) := by exact_mod_cast hpowN
  have hpowlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, hm, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hnp.ne'] at hpowlog
  have hlogN := Real.log_le_log hnp (by linarith : (N:ℝ) ≤ (N:ℝ)+2)
  have hlog2 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith : (2:ℝ) ≤ (N:ℝ)+2)
  have hlog2p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply (le_div_iff₀ hlog2p).mpr
  change ((m.log2 + 1 : ℕ) : ℝ) * Real.log 2 ≤ _
  push_cast
  nlinarith

/-- The dyadic cutoff converts any linear-degree center estimate with the stated constant into
the unit Laplace weighted derivative bound. -/
theorem derivative_log_of_center
    (center : ∀ (n : ℕ) (P : Polynomial ℝ), P.natDegree ≤ n →
      ∀ R M : ℝ, 0 < R → 0 ≤ M → (∀ x, |x| ≤ R → |P.eval x| ≤ M) →
      |P.derivative.eval 0| ≤ (2*Real.exp 1) * ((n:ℝ)+1)/R * M)
    (N : ℕ) (hN : 2 ≤ N) (R : Polynomial ℝ) (hR : R.natDegree ≤ 2*N)
    (M : ℝ) (hM : WeightedBound R M) :
    WeightedBound R.derivative (derivativeConstant * Real.log ((N:ℝ)+2) * M) := by
  apply (derivative_global_iff_origin (2*N) (derivativeConstant * Real.log ((N:ℝ)+2))).mpr ?_
    R hR M hM
  clear R hR M hM
  intro P hdeg M hbound
  let k := (2*N).log2+1
  let L : ℕ := 2^k
  let n := L*(1+4*k)
  let D := dyadicCutoff k
  let S := P*D
  have hk : 0 < k := by dsimp [k]; omega
  have hL : 0 < L := by dsimp [L]; positivity
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  have hLbound : 2*N ≤ L := Nat.lt_log2_self.le
  have hSdeg : S.natDegree ≤ n := by
    have hD : D.natDegree ≤ 4*L*k := dyadicCutoff_degree k
    calc
      _ ≤ P.natDegree + D.natDegree := natDegree_mul_le
      _ ≤ L + 4*L*k := Nat.add_le_add (hdeg.trans hLbound) hD
      _ = n := by dsimp [n]; ring
  have hS (x : ℝ) (hx : |x| ≤ (L:ℝ)) : |S.eval x| ≤ 3*M := by
    rw [show S.eval x = P.eval x * D.eval x by simp [S], abs_mul]
    calc
      _ ≤ |P.eval x| * (3*weight x) :=
        mul_le_mul_of_nonneg_left (dyadicCutoff_decay hk hx) (abs_nonneg _)
      _ = 3 * (|P.eval x| * weight x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound x) (by norm_num)
  have hM : 0 ≤ M := by
    have h := hbound 0
    rw [weight_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hSd : S.derivative.eval 0 = P.derivative.eval 0 := by
    simp [S, D, derivative_mul, dyadicCutoff_one, dyadicCutoff_derivative_zero]
  have h := center n S hSdeg L (3*M) hLp (by positivity) hS
  rw [hSd] at h
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hrate : ((n:ℝ)+1)/(L:ℝ) ≤ 6*(k:ℝ) := by
    apply (div_le_iff₀ hLp).2
    dsimp [n]
    push_cast
    have hc := mul_nonneg (show 0 ≤ (L:ℝ)-1 by linarith) (show 0 ≤ 2*(k:ℝ)-1 by linarith)
    nlinarith
  have hklog : (k:ℝ) ≤ 3 * Real.log ((N:ℝ)+2) / Real.log 2 := dyadic_log_bound N hN
  calc
    _ ≤ (2*Real.exp 1) * (((n:ℝ)+1)/(L:ℝ)) * (3*M) := h.trans_eq (by ring)
    _ ≤ (2*Real.exp 1) * (6*(k:ℝ)) * (3*M) := by gcongr
    _ ≤ (2*Real.exp 1) * (6*(3*Real.log ((N:ℝ)+2)/Real.log 2)) * (3*M) := by gcongr
    _ = _ := by unfold derivativeConstant; ring

#print axioms derivative_log_of_center
end LCLaplace

end

section -- CenterBernstein


open Polynomial
open scoped BigOperators

namespace LCLaplace

private noncomputable def joukowski (z : ℂ) : ℂ := (z + z⁻¹)/2

private noncomputable def liftPolynomial (n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  P.sum fun i a => C (a / (2 : ℂ)^i) * X^(n-i) * (X^2+1)^i

private theorem eval_liftPolynomial (n : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    (liftPolynomial n P).eval z = z^n * P.eval (joukowski z) := by
  have hj : z * joukowski z = (z^2+1)/2 := by
    unfold joukowski
    field_simp [hz]
    <;> ring
  rw [liftPolynomial, eval_sum, eval_eq_sum]
  unfold Polynomial.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hdeg
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  calc
    _ = P.coeff i * (z^(n-i) * ((z^2+1)/2)^i) := by rw [div_pow]; ring
    _ = P.coeff i * (z^(n-i) * (z^i * (joukowski z)^i)) := by rw [← hj, mul_pow]
    _ = _ := by
      rw [← mul_assoc (z^(n-i)), ← pow_add, Nat.sub_add_cancel hin]
      ring

private theorem joukowski_of_unit {z : ℂ} (hz : ‖z‖ = 1) :
    joukowski z = (z.re : ℂ) := by
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [joukowski, hinv, ← Complex.re_eq_add_conj]

private theorem liftPolynomial_ball_bound (n : ℕ) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ n) (M : ℝ)
    (hb : ∀ x : ℝ, |x| ≤ 1 → ‖P.eval (x : ℂ)‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(liftPolynomial n P).eval z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball (0 : ℂ) 1) Metric.isBounded_ball (liftPolynomial n P).differentiable.diffContOnCl
  · intro w hw
    have hw' : ‖w‖ = 1 := by
      rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hw
      simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hne : w ≠ 0 := by intro h; simp [h] at hw'
    rw [eval_liftPolynomial n P hdeg hne, norm_mul, norm_pow, hw', one_pow, one_mul,
      joukowski_of_unit hw']
    exact hb w.re ((Complex.abs_re_le_norm w).trans hw'.le)
  · rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz

private theorem joukowski_eq_inv (z : ℂ) : joukowski z⁻¹ = joukowski z := by
  simp [joukowski, add_comm]

private theorem joukowski_ball_bound (n : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ n)
    (M : ℝ) (hb : ∀ x : ℝ, |x| ≤ 1 → ‖P.eval (x : ℂ)‖ ≤ M)
    {u : ℂ} (hu : u ≠ 0) (hu' : ‖u‖ ≤ 1) :
    ‖P.eval (joukowski u)‖ ≤ M * (‖u‖⁻¹)^n := by
  have h := liftPolynomial_ball_bound n P hdeg M hb hu'
  rw [eval_liftPolynomial n P hdeg hu, norm_mul, norm_pow] at h
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0 < ‖u‖^n)).mpr (by simpa [mul_comm] using h)

private theorem center_ball_lower {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1/2) {z : ℂ}
    (hz : z ∈ Metric.closedBall Complex.I ε) : 1-ε ≤ ‖z‖ := by
  have hd : ‖z-Complex.I‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hinv := norm_sub_le Complex.I z
  have hI : (1:ℝ) ≤ ‖z‖ + ‖z-Complex.I‖ := by
    calc
      _ = ‖Complex.I‖ := Complex.norm_I.symm
      _ = ‖z + (Complex.I-z)‖ := by congr 1; ring
      _ ≤ ‖z‖ + ‖Complex.I-z‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  linarith

private theorem center_ball_upper {ε : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall Complex.I ε) : ‖z‖ ≤ 1+ε := by
  have hd : ‖z-Complex.I‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  calc
    _ = ‖Complex.I + (z-Complex.I)‖ := by congr 1; ring
    _ ≤ ‖Complex.I‖ + ‖z-Complex.I‖ := norm_add_le _ _
    _ ≤ _ := by simpa [Complex.norm_I] using add_le_add_left hd (1:ℝ)

private theorem joukowski_at_I : joukowski Complex.I = 0 := by
  simp [joukowski, Complex.inv_I]

private theorem joukowski_derivative_at_I : HasDerivAt joukowski 1 Complex.I := by
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have h := ((hasDerivAt_id Complex.I).add ((hasDerivAt_id Complex.I).inv hi)).div_const (2:ℂ)
  have hv : (1 + -(1:ℂ)/(Complex.I^2))/2 = 1 := by
    simp [Complex.I_sq]
  rw [← hv]
  exact h

/-- A linear degree bound at the center of the unit interval.
The proof applies maximum modulus after the Joukowski transform and then Cauchy's estimate. -/
theorem derivative_unit_interval (n : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ M) :
    |P.derivative.eval 0| ≤ 2*Real.exp 1*(n+1)*M := by
  let Q := P.map Complex.ofRealHom
  have hQ : Q.natDegree ≤ n := natDegree_map_le.trans hdeg
  have hQb (x : ℝ) (hx : |x| ≤ 1) : ‖Q.eval (x : ℂ)‖ ≤ M := by
    have he : Q.eval (x:ℂ) = Complex.ofReal (P.eval x) :=
      eval_map_apply Complex.ofRealHom (p := P) x
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact hb x hx
  let ε : ℝ := 1/(2*((n:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hhalf : ε ≤ 1/2 := by
    dsimp [ε]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    nlinarith
  have hne {z : ℂ} (hz : z ∈ Metric.closedBall Complex.I ε) : z ≠ 0 := by
    have h := center_ball_lower hε hhalf hz
    intro heq
    rw [heq, norm_zero] at h
    linarith
  have hdiff : DiffContOnCl ℂ (fun z => Q.eval (joukowski z)) (Metric.ball Complex.I ε) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball Complex.I hε.ne']
    intro z hz
    have hd : DifferentiableAt ℂ joukowski z := by
      unfold joukowski
      fun_prop (disch := exact hne hz)
    exact (Q.differentiableAt.comp z hd).differentiableWithinAt
  have hpow : (1+2*ε)^n ≤ Real.exp 1 := by
    have he := (Real.add_one_le_exp (2*ε))
    calc
      _ ≤ (Real.exp (2*ε))^n := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = Real.exp ((n:ℝ)*(2*ε)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have heq : 2*ε = 1/((n:ℝ)+1) := by
          dsimp [ε]
          field_simp
        rw [heq, mul_one_div]
        apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
        linarith
  have hCircle (z : ℂ) (hz : z ∈ Metric.sphere Complex.I ε) :
      ‖Q.eval (joukowski z)‖ ≤ M * Real.exp 1 := by
    have hz' := Metric.sphere_subset_closedBall hz
    have hz0 := hne hz'
    have hlo := center_ball_lower hε hhalf hz'
    have hhi := center_ball_upper hz'
    have hchoose : ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ ≤ 1 ∧ ‖u‖⁻¹ ≤ 1+2*ε ∧
        joukowski u = joukowski z := by
      by_cases hzle : ‖z‖ ≤ 1
      · refine ⟨z,hz0,hzle,?_,rfl⟩
        apply (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hz0)).mpr
        have hprod := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1+2*ε by positivity)
        nlinarith [mul_nonneg hε.le (show 0 ≤ 1-2*ε by linarith)]
      · refine ⟨z⁻¹, inv_ne_zero hz0,?_,?_,joukowski_eq_inv z⟩
        · rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hz0)]
          exact le_of_not_ge hzle
        · rw [norm_inv, inv_inv]
          linarith
    obtain ⟨u,hu0,hu1,hu2,hj⟩ := hchoose
    rw [← hj]
    exact (joukowski_ball_bound n Q hQ M hQb hu0 hu1).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hu2 n).trans hpow) hM)
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε hdiff hCircle
  have hd := (Q.hasDerivAt (joukowski Complex.I)).comp Complex.I joukowski_derivative_at_I
  rw [mul_one, joukowski_at_I] at hd
  rw [show deriv (fun z => Q.eval (joukowski z)) Complex.I =
    Q.derivative.eval 0 from hd.deriv] at hC
  have hQr : ‖Q.derivative.eval 0‖ = |P.derivative.eval 0| := by
    have hh : Q.derivative.eval 0 = ((P.derivative.eval 0 : ℝ) : ℂ) := by
      change (P.map Complex.ofRealHom).derivative.eval (Complex.ofRealHom 0) =
        Complex.ofRealHom (P.derivative.eval 0)
      rw [derivative_map, eval_map_apply]
    rw [hh, Complex.norm_real, Real.norm_eq_abs]
  rw [hQr] at hC
  calc
    _ ≤ M * Real.exp 1 / ε := hC
    _ = _ := by
      dsimp [ε]
      rw [div_div_eq_mul_div, div_one]
      ring

/-- Rescale the center estimate to an arbitrary positive radius. -/
theorem derivative_bounded_interval (n : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (hb : ∀ x : ℝ, |x| ≤ R → |P.eval x| ≤ M) :
    |P.derivative.eval 0| ≤ (2*Real.exp 1) * ((n:ℝ)+1)/R * M := by
  let Q := P.comp (C R * X)
  have hq : Q.natDegree ≤ n := by
    have hb : (C R * X : Polynomial ℝ).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hb).trans (by simpa using hdeg))
  have h1 (x : ℝ) (hx : |x| ≤ 1) : |Q.eval x| ≤ M := by
    have hxr : |R*x| ≤ R := by rw [abs_mul, abs_of_pos hR]; nlinarith
    simpa [Q, eval_comp] using hb (R*x) hxr
  have hd : Q.derivative.eval 0 = P.derivative.eval 0 * R := by
    simp [Q, derivative_comp, derivative_mul, eval_comp]
    ring
  have h := derivative_unit_interval n Q hq M hM h1
  rw [hd, abs_mul, abs_of_pos hR] at h
  have h' := (le_div_iff₀ hR).mpr h
  calc
    _ ≤ (2 * Real.exp 1 * ((n:ℝ) + 1) * M)/R := h'
    _ = _ := by ring

#print axioms derivative_unit_interval
#print axioms derivative_bounded_interval
end LCLaplace

end

section -- LaplaceDerivativeFinal


open Polynomial

namespace LCLaplace

/-- Unit Laplace weighted Markov bound in the precise form used in Lemma 4.11. -/
theorem weighted_derivative_log (N : ℕ) (hN : 2 ≤ N)
    (R : Polynomial ℝ) (hR : R.natDegree ≤ 2*N) (M : ℝ)
    (hM : ∀ t, |R.eval t| * Real.exp (-|t|) ≤ M) (t : ℝ) :
    |R.derivative.eval t| * Real.exp (-|t|) ≤
      derivativeConstant * Real.log ((N:ℝ)+2) * M :=
  derivative_log_of_center derivative_bounded_interval N hN R hR M hM t

#print axioms weighted_derivative_log
end LCLaplace

end

section -- LaplaceEvalFromDerivative


open MeasureTheory
open Set
open Polynomial

namespace LCLaplaceEval

private theorem weight_compare {x t : ℝ} (ht : |t - x| ≤ 1) :
    Real.exp (-|x|) ≤ 3 * Real.exp (-|t|) := by
  have htriangle : |t| ≤ |x| + 1 := by
    calc
      |t| = |(t - x) + x| := by rw [sub_add_cancel]
      _ ≤ |t - x| + |x| := abs_add_le _ _
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp (1 + -|t|) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 * Real.exp (-|t|) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_nonneg _)

theorem polynomial_weight_bdd (q : Polynomial ℝ) :
    BddAbove (Set.range fun x : ℝ => q.eval x * Real.exp (-|x|)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨P+Q, ?_⟩
    rintro v ⟨x,rfl⟩
    change (p + q).eval x * Real.exp (-|x|) ≤ P+Q
    rw [eval_add, add_mul]
    exact add_le_add (hP ⟨x,rfl⟩) (hQ ⟨x,rfl⟩)
  | monomial n c =>
    refine ⟨|c| * (n.factorial : ℝ), ?_⟩
    rintro v ⟨x,rfl⟩
    have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpower := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n)
    have hunit : |x|^n * Real.exp (-|x|) ≤ (n.factorial : ℝ) := by
      calc
        _ ≤ (Real.exp |x| * (n.factorial : ℝ)) * Real.exp (-|x|) :=
          mul_le_mul_of_nonneg_right hpower (Real.exp_nonneg _)
        _ = _ := by rw [mul_comm (Real.exp |x|), mul_assoc, ← Real.exp_add]; simp
    change (monomial n c).eval x * Real.exp (-|x|) ≤ _
    rw [eval_monomial]
    calc
      _ ≤ |c * x^n| * Real.exp (-|x|) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
      _ = |c| * (|x|^n * Real.exp (-|x|)) := by rw [abs_mul, abs_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit (abs_nonneg _)

/-- A polynomial cannot concentrate a large weighted maximum on an interval
shorter than a constant times the inverse of its weighted derivative bound. -/
theorem eval_le_of_derivative (q : Polynomial ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ x : ℝ, 0 ≤ q.eval x) (hint : Integrable (fun x : ℝ => q.eval x * Real.exp (-|x|)))
    (hderiv : ∀ t : ℝ, |q.derivative.eval t| * Real.exp (-|t|) ≤
        K * sSup (Set.range fun x : ℝ => q.eval x * Real.exp (-|x|))) (t : ℝ) :
    q.eval t * Real.exp (-|t|) ≤ 72 * (K+1) * (∫ x : ℝ, q.eval x * Real.exp (-|x|)) := by
  let f (x : ℝ) := q.eval x * Real.exp (-|x|)
  let M : ℝ := sSup (Set.range f)
  have hbound (x : ℝ) : f x ≤ M := le_csSup (polynomial_weight_bdd q) ⟨x,rfl⟩
  have hnonneg (x : ℝ) : 0 ≤ f x := mul_nonneg (hq x) (Real.exp_nonneg _)
  change f t ≤ 72 * (K+1) * (∫ x : ℝ, f x)
  have hintnonneg : 0 ≤ ∫ x : ℝ, f x := integral_nonneg hnonneg
  apply (hbound t).trans
  by_cases hM : 0 < M
  · obtain ⟨_, ⟨x,rfl⟩, hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
      (show M/2 < M by linarith)
    let δ : ℝ := 1/(12*(K+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hK1 : 0 < 12*(K+1) := by positivity
    have hδle : δ ≤ 1 := by
      dsimp [δ]
      exact (div_le_iff₀ hK1).mpr (by linarith)
    have hδeq : δ * (12*(K+1)) = 1 := div_mul_cancel₀ _ hK1.ne'
    have hδK : K*δ ≤ 1/12 := by nlinarith
    have hxmem : x ∈ Set.Icc (x-δ) (x+δ) := ⟨by linarith,by linarith⟩
    have hdist (y : ℝ) (hy : y ∈ Set.Icc (x-δ) (x+δ)) : |y-x| ≤ δ :=
      abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hwpos : 0 < Real.exp (-|x|) := Real.exp_pos _
    let B := 3*(K*M) / Real.exp (-|x|)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hBbound (y : ℝ) (hy : y ∈ Set.Icc (x-δ) (x+δ)) :
        |q.derivative.eval y| ≤ B := by
      apply (le_div_iff₀ hwpos).mpr
      calc
        _ ≤ |q.derivative.eval y| * (3*Real.exp (-|y|)) :=
          mul_le_mul_of_nonneg_left (weight_compare ((hdist y hy).trans hδle)) (abs_nonneg _)
        _ = 3*(|q.derivative.eval y| * Real.exp (-|y|)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hderiv y) (by norm_num)
    have hlocal (y : ℝ) (hy : y ∈ Set.Icc (x-δ) (x+δ)) : M/12 ≤ f y := by
      have hmean := (convex_Icc (x-δ) (x+δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z : ℝ => q.eval z) (f' := fun z : ℝ => q.derivative.eval z)
        (fun z _ => (q.hasDerivAt z).hasDerivWithinAt)
        (fun z hz => by rw [Real.norm_eq_abs]; exact hBbound z hz) hxmem hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmean
      have hdiff : |q.eval y - q.eval x| * Real.exp (-|x|) ≤ M/4 := by
        calc
          _ ≤ (B * |y-x|) * Real.exp (-|x|) := mul_le_mul_of_nonneg_right hmean hwpos.le
          _ = 3*(K*M)*|y-x| := by dsimp [B]; field_simp
          _ ≤ 3*(K*M)*δ := mul_le_mul_of_nonneg_left (hdist y hy) (by positivity)
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hδK hM.le]
      have hqwx : M/4 ≤ q.eval y * Real.exp (-|x|) := by
        change M/2 < q.eval x * Real.exp (-|x|) at hx
        have hlo := mul_le_mul_of_nonneg_right (neg_abs_le (q.eval y - q.eval x)) hwpos.le
        linarith
      have hcompare := mul_le_mul_of_nonneg_left
        (weight_compare ((hdist y hy).trans hδle)) (hq y)
      change M/12 ≤ q.eval y * Real.exp (-|y|)
      nlinarith
    have hordered : x - δ ≤ x + δ := by linarith
    have hIlow : (x+δ - (x-δ)) * (M/12) ≤ ∫ y in x-δ..x+δ, f y := by
      have hc : IntervalIntegrable (fun _ : ℝ => M/12) volume (x-δ) (x+δ) :=
        continuous_const.intervalIntegrable _ _
      have hh := intervalIntegral.integral_mono_on hordered hc hint.intervalIntegrable hlocal
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
    have hIhi : (∫ y in x-δ..x+δ, f y) ≤ ∫ y : ℝ, f y := by
      rw [intervalIntegral.integral_of_le hordered]
      exact setIntegral_le_integral hint (Filter.Eventually.of_forall hnonneg)
    have heq : (x+δ - (x-δ)) * (M/12) = M/(72*(K+1)) := by
      dsimp [δ]
      field_simp
      ring
    have hmdiv := hIlow.trans hIhi
    rw [heq] at hmdiv
    simpa only [mul_comm (72*(K+1))] using (div_le_iff₀ (by positivity : 0 < 72*(K+1))).mp hmdiv
  · exact (le_of_not_gt hM).trans (by positivity)

/-- Specialization to the square of a normalized polynomial. -/
theorem square_eval_le_of_derivative (p : Polynomial ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hint : Integrable (fun x : ℝ => p.eval x ^ 2 * Real.exp (-|x|)))
    (hderiv : ∀ t : ℝ, |(p^2).derivative.eval t| * Real.exp (-|t|) ≤
        K * sSup (Set.range fun x : ℝ => p.eval x ^ 2 * Real.exp (-|x|))) (t : ℝ) :
    p.eval t ^ 2 * Real.exp (-|t|) ≤ 72 * (K+1) * (∫ x : ℝ, p.eval x ^ 2 * Real.exp (-|x|)) := by
  have h := eval_le_of_derivative (p^2) hK
    (by simpa only [eval_pow] using fun x => sq_nonneg (p.eval x))
    (by simpa only [eval_pow] using hint) (by simpa only [eval_pow] using hderiv) t
  simp_rw [eval_pow] at h
  exact h

#print axioms polynomial_weight_bdd
#print axioms eval_le_of_derivative
#print axioms square_eval_le_of_derivative

end LCLaplaceEval

end

section -- LaplaceEvalLog


open MeasureTheory
open Polynomial

namespace LCLaplaceEval

/-- For the unit Laplace weight, the logarithmic derivative field (C.3)
implies the weighted evaluation field (C.2). The doubled degree cutoff in
the derivative premise is needed to apply it to the square of the polynomial. -/
theorem logarithmic_evaluation_of_derivative (N : ℕ) (hN : 2 ≤ N) (A : ℝ) (hA : 0 ≤ A)
    (hD : ∀ R : Polynomial ℝ, R.natDegree ≤ 2*N → ∀ M : ℝ,
      (∀ x : ℝ, |R.eval x| * Real.exp (-|x|) ≤ M) → ∀ t : ℝ,
        |R.derivative.eval t| * Real.exp (-|t|) ≤ A * Real.log ((N : ℝ)+2) * M)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ N) (t : ℝ) :
    p.eval t ^ 2 * Real.exp (-|t|) ≤
      (72*(A+1)) * Real.log ((N : ℝ)+2) * (∫ x : ℝ, p.eval x ^ 2 * Real.exp (-|x|)) := by
  let B : ℝ := Real.log ((N : ℝ)+2)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : 1 ≤ B := by
    dsimp [B]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  let f (x : ℝ) := p.eval x ^ 2 * Real.exp (-|x|)
  let M : ℝ := sSup (Set.range f)
  have hbdd : BddAbove (Set.range f) := by
    have h := polynomial_weight_bdd (p^2)
    simp_rw [eval_pow] at h
    exact h
  have hqbound (x : ℝ) : |(p^2).eval x| * Real.exp (-|x|) ≤ M := by
    rw [eval_pow, abs_of_nonneg (sq_nonneg _)]
    exact le_csSup hbdd ⟨x,rfl⟩
  have hqdeg : (p^2).natDegree ≤ 2*N := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hp)
  have hint : Integrable f := by
    have h := LCoeff.integrable_poly_ABSpower_weight (p^2) 1 (by decide) (a := 1) (by norm_num)
    simpa only [f, eval_pow, pow_one, neg_mul, one_mul] using h
  have h := square_eval_le_of_derivative p (K := A*B) (by positivity) hint
       (hD _ hqdeg M hqbound) t
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))
  change 72*(A*B+1) ≤ (72*(A+1))*B
  nlinarith

#print axioms logarithmic_evaluation_of_derivative

end LCLaplaceEval

end

section -- LaplaceFGR

namespace LCFreudBridge


open MeasureTheory Polynomial Set

namespace LCLaplace

noncomputable def weight (x : ℝ) : ℝ := Real.exp (-|x|)

noncomputable def normSq (p : Polynomial ℝ) : ℝ := ∫ x : ℝ, (p.eval x)^2 * weight x

theorem weight_nonneg (x : ℝ) : 0 ≤ weight x := (Real.exp_pos _).le

theorem integrable_abs_pow_weight (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k * weight x) := by
  have hs : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbase := integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) hs zero_lt_one
  have hright : IntegrableOn (fun x : ℝ => |x|^k * weight x) (Ioi 0) := by
    apply hbase.congr_fun _ measurableSet_Ioi
    intro x hx
    simp [weight, abs_of_pos (Set.mem_Ioi.mp hx), Real.rpow_natCast]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hright⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, weight, neg_preimage, neg_Iio, neg_zero] using hright

theorem integrable_polynomial_weight (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * weight x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have ha := hp.add hq
    change Integrable (fun x : ℝ => p.eval x * weight x + q.eval x * weight x) at ha
    simpa only [eval_add, add_mul] using ha
  | monomial n c =>
    have h := (integrable_abs_pow_weight n).const_mul |c|
    have hcont : Continuous fun x : ℝ => (monomial n c).eval x * weight x :=
      (monomial n c).continuous.mul (by unfold weight; fun_prop)
    refine h.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    simp [Real.norm_eq_abs, eval_monomial, abs_of_nonneg (weight_nonneg x), mul_assoc]

theorem integrable_square_weight (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => (p.eval x)^2 * weight x) := by
  convert integrable_polynomial_weight (p^2) using 1
  funext x
  rw [Polynomial.eval_pow]

noncomputable def evenPart (p : Polynomial ℝ) : Polynomial ℝ :=
  C (1/2 : ℝ) * (p + p.comp (-X))

theorem eval_evenPart (p : Polynomial ℝ) (x : ℝ) :
    (evenPart p).eval x = (p.eval x + p.eval (-x)) / 2 := by
  simp [evenPart, eval_comp]
  ring

theorem evenPart_degree (p : Polynomial ℝ) : (evenPart p).natDegree ≤ p.natDegree := by
  apply (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans ?_)
  apply max_le le_rfl
  exact natDegree_comp_le.trans (by simp)

theorem evenPart_even (p : Polynomial ℝ) (x : ℝ) :
    (evenPart p).eval (-x) = (evenPart p).eval x := by
  simp only [eval_evenPart, neg_neg, add_comm]

theorem evenPart_zero (p : Polynomial ℝ) : (evenPart p).eval 0 = p.eval 0 := by
  rw [eval_evenPart, neg_zero]
  ring

theorem evenPart_normSq (p : Polynomial ℝ) : normSq (evenPart p) ≤ normSq p := by
  have hp := integrable_square_weight p
  have hc : Integrable (fun x : ℝ => (p.eval (-x))^2 * weight x) := by
    have h := integrable_square_weight (p.comp (-X))
    simpa only [eval_comp, eval_neg, eval_X] using h
  have hsum : Integrable (fun x : ℝ =>
      ((p.eval x)^2 * weight x + (p.eval (-x))^2 * weight x) / 2) := by
    have hv := hp.add hc
    change Integrable (fun x : ℝ => (p.eval x)^2 * weight x + (p.eval (-x))^2 * weight x) at hv
    exact hv.div_const 2
  have hpoint (x : ℝ) : ((evenPart p).eval x)^2 * weight x ≤
      ((p.eval x)^2 * weight x + (p.eval (-x))^2 * weight x) / 2 := by
    rw [eval_evenPart]
    have hmid : ((p.eval x + p.eval (-x)) / 2)^2 ≤ ((p.eval x)^2 + (p.eval (-x))^2) / 2 := by
      nlinarith [sq_nonneg (p.eval x - p.eval (-x))]
    calc
      _ ≤ (((p.eval x)^2 + (p.eval (-x))^2) / 2) * weight x :=
        mul_le_mul_of_nonneg_right hmid (weight_nonneg x)
      _ = _ := by ring
  calc
    normSq (evenPart p) ≤ ∫ x : ℝ, ((p.eval x)^2 * weight x + (p.eval (-x))^2 * weight x) / 2 :=
      integral_mono (integrable_square_weight _) hsum hpoint
    _ = normSq p := by
      rw [integral_div, integral_add hp hc]
      have hneg : (∫ x : ℝ, (p.eval (-x))^2 * weight x) = normSq p := by
        have hh := integral_neg_eq_self (fun x : ℝ => (p.eval x)^2 * weight x) volume
        simpa only [weight, abs_neg, normSq] using hh
      rw [hneg]
      unfold normSq
      ring

theorem normSq_nonneg (p : Polynomial ℝ) : 0 ≤ normSq p :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (weight_nonneg x)

/-- Logarithmic factor in Freud–Giroux–Rahman, Theorem 2.1, indexed by degree cutoff N+1. -/
noncomputable def localLog (N : ℕ) (x : ℝ) : ℝ :=
  Real.log (((N : ℝ) + 1 + Real.exp 1 * |x|) / (1 + |x|))

theorem localLog_pos {N : ℕ} (hN : 2 ≤ N) (x : ℝ) : 0 < localLog N x := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hm := mul_le_mul_of_nonneg_right he (abs_nonneg x)
  apply Real.log_pos
  apply (lt_div_iff₀ (by positivity)).mpr
  nlinarith

theorem localLog_le {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    localLog N x ≤ Real.log ((N : ℝ) + 2) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold localLog
  apply Real.log_le_log (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  have hE : Real.exp 1 ≤ (N : ℝ) + 2 := by linarith [Real.exp_one_lt_three]
  have hm := mul_le_mul_of_nonneg_right hE (abs_nonneg x)
  nlinarith

theorem bandwidth_le_two_localLog_zero {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N : ℝ) + 2) ≤ 2 * localLog N 0 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (N : ℝ) + 2 ≤ ((N : ℝ) + 1)^2 := by nlinarith [sq_nonneg (N : ℝ)]
  simp only [localLog, abs_zero, mul_zero, add_zero, div_one]
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h2

/-- Variational data in FGR78 with the origin upper bound and every-x lower bound.
The lower bound uses the remark immediately after Theorem 2.1. -/
structure ChristoffelHypothesis (lo hi : ℝ) : Prop where
  lower : ∀ N : ℕ, 2 ≤ N → ∀ x : ℝ, ∀ p : Polynomial ℝ,
    p.natDegree ≤ N → p.eval x = 1 → lo * weight x / localLog N x ≤ normSq p
  origin : ∀ N : ℕ, 2 ≤ N → ∃ p : Polynomial ℝ,
    p.natDegree ≤ N ∧ p.eval 0 = 1 ∧ normSq p ≤ hi / localLog N 0

theorem unit_seed_and_evaluation_of_fgr {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (fgr : ChristoffelHypothesis lo hi) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, 2 ≤ N →
      (∃ p : Polynomial ℝ, p.natDegree ≤ N ∧ p.eval 0 = 1 ∧
        (∀ x, p.eval (-x) = p.eval x) ∧ normSq p ≤ A / Real.log ((N : ℝ) + 2)) ∧
      (∀ p : Polynomial ℝ, p.natDegree ≤ N → ∀ x : ℝ,
        (p.eval x)^2 * weight x ≤ A * Real.log ((N : ℝ)+2) * normSq p) := by
  let A : ℝ := 1 + 2*hi + lo⁻¹
  have hAi : lo⁻¹ ≤ A := by dsimp [A]; linarith
  have hAh : 2*hi ≤ A := by dsimp [A]; linarith [inv_pos.mpr hlo]
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [inv_pos.mpr hlo]
  refine ⟨A,hA1,?_⟩
  intro N hN
  let B := Real.log ((N : ℝ)+2)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : 0 < B := by
    apply Real.log_pos
    linarith
  constructor
  · obtain ⟨p,hd,h0,hm⟩ := fgr.origin N hN
    refine ⟨evenPart p,(evenPart_degree p).trans hd,(evenPart_zero p).trans h0,evenPart_even p,
      (evenPart_normSq p).trans (hm.trans ?_)⟩
    have hp := localLog_pos hN 0
    apply (div_le_div_iff₀ hp hB).mpr
    calc
      hi * B ≤ hi * (2 * localLog N 0) :=
        mul_le_mul_of_nonneg_left (bandwidth_le_two_localLog_zero hN) hhi
      _ = (2*hi)*localLog N 0 := by ring
      _ ≤ A * localLog N 0 := mul_le_mul_of_nonneg_right hAh hp.le
  · intro p hd x
    by_cases hpx : p.eval x = 0
    · rw [hpx,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul]
      exact mul_nonneg (mul_nonneg (by linarith) hB.le) (normSq_nonneg p)
    let p' := C (p.eval x)⁻¹ * p
    have hb : p'.eval x = 1 := by simp [p', hpx]
    have hnorm : normSq p' = (p.eval x)⁻¹^2 * normSq p := by
      unfold normSq
      simp only [p',eval_mul,eval_C,mul_pow,mul_assoc]
      rw [integral_const_mul]
    have hlo' := fgr.lower N hN x p' ((natDegree_C_mul_le _ _).trans hd) hb
    rw [hnorm] at hlo'
    have hx := localLog_pos hN x
    have hs : 0 < (p.eval x)^2 := sq_pos_of_ne_zero hpx
    have hl := (div_le_iff₀ hx).mp hlo'
    have hm := mul_le_mul_of_nonneg_left hl hs.le
    have hh : (p.eval x)^2 * ((p.eval x)⁻¹^2 * normSq p * localLog N x) =
        normSq p * localLog N x := by field_simp
    rw [hh] at hm
    have hk : (p.eval x)^2 * weight x ≤ lo⁻¹ * localLog N x * normSq p := by
      have hcancel : lo⁻¹ * localLog N x * normSq p * lo =
          localLog N x * normSq p := by field_simp
      suffices hsolve : (p.eval x)^2 * weight x * lo ≤
          (lo⁻¹ * localLog N x * normSq p) * lo by
        exact (mul_le_mul_iff_left₀ hlo).mp hsolve
      rw [hcancel]
      linarith only [hm]
    refine hk.trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg p))
    exact mul_le_mul hAi (localLog_le hN x) hx.le (by linarith)

#print axioms unit_seed_and_evaluation_of_fgr

end LCLaplace

end LCFreudBridge

end

section -- SechKernel

namespace LCFreudBridge


open MeasureTheory Polynomial
open scoped BigOperators

namespace LCLaplace.Sech

noncomputable section

/-- DLMF 18.22.8 with lambda = 1/2, phi = pi/2, and argument x/pi. -/
def Q : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C (2 / Real.pi) * X
  | n + 2 => C (((n : ℝ) + 2)⁻¹) *
    (C (2 / Real.pi) * X * Q (n + 1) - C ((n : ℝ) + 1) * Q n)

theorem Q_degree_le (n : ℕ) : (Q n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one =>
    exact (natDegree_C_mul_le _ _).trans (by simp)
  | more n hn hn' =>
    change (C (((n : ℝ) + 2)⁻¹) *
      (C (2 / Real.pi) * X * Q (n + 1) - C ((n : ℝ) + 1) * Q n)).natDegree ≤ n + 2
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have hC := natDegree_C_mul_le (2 / Real.pi) (X : Polynomial ℝ)
      rw [natDegree_X] at hC
      omega
    · exact (natDegree_C_mul_le _ _).trans (hn.trans (by omega))

theorem Q_parity (n : ℕ) (x : ℝ) : (Q n).eval (-x) = (-1 : ℝ)^n * (Q n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => simp [Q]
  | more n hn hn' =>
    simp only [Q, eval_mul, eval_sub, eval_C, eval_X, hn, hn', pow_succ]
    ring

theorem Q_even (k : ℕ) (x : ℝ) : (Q (2*k)).eval (-x) = (Q (2*k)).eval x := by
  rw [Q_parity]
  norm_num [pow_mul]

def value (k : ℕ) : ℝ := (Q (2*k)).eval 0

theorem value_zero : value 0 = 1 := by simp [value, Q]

theorem value_step (k : ℕ) :
    value (k+1) * (2*(k : ℝ)+2) = -value k * (2*(k : ℝ)+1) := by
  unfold value
  rw [show 2*(k+1) = 2*k+2 by omega]
  simp only [Q, eval_mul, eval_sub, eval_C, eval_X, mul_zero, zero_mul, zero_sub]
  push_cast
  have h : (2*(k : ℝ)+2) ≠ 0 := by positivity
  field_simp [h]

theorem value_square_bound (k : ℕ) : 1 ≤ value k ^ 2 * (4*(k : ℝ)+1) := by
  induction k with
  | zero => norm_num [value_zero]
  | succ k ih =>
    have hstep := congrArg (fun x : ℝ => x^2) (value_step k)
    simp only [mul_pow, even_two.neg_pow] at hstep
    have hc : 0 < (2*(k : ℝ)+2)^2 := by positivity
    apply le_of_mul_le_mul_right _ hc
    calc
      1 * (2*(k : ℝ)+2)^2 ≤
          (value k ^ 2 * (4*(k : ℝ)+1)) * (2*(k : ℝ)+2)^2 :=
        mul_le_mul_of_nonneg_right ih hc.le
      _ ≤ (value k ^ 2 * (2*(k : ℝ)+1)^2) * (4*(k : ℝ)+5) := by
        have hd : (2*(k : ℝ)+1)^2 * (4*(k : ℝ)+5) =
            (4*(k : ℝ)+1) * (2*(k : ℝ)+2)^2 + 1 := by ring
        rw [mul_assoc, mul_assoc, hd, mul_add]
        exact le_add_of_nonneg_right (by simpa only [mul_one] using sq_nonneg (value k))
      _ = (value (k+1)^2 * (4*((k+1 : ℕ) : ℝ)+1)) * (2*(k : ℝ)+2)^2 := by
        rw [← hstep, Nat.cast_succ]
        ring

def kernelValue (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), value i ^ 2

theorem kernelValue_bound (k : ℕ) : Real.log ((k : ℝ)+2)/4 ≤ kernelValue k := by
  have hh := log_add_one_le_harmonic (k+1)
  rw [harmonic] at hh
  simp only [Nat.cast_add, Nat.cast_one, Rat.cast_sum, Rat.cast_inv] at hh
  push_cast at hh
  rw [add_assoc] at hh
  norm_num at hh
  calc
    _ ≤ (∑ i ∈ Finset.range (k+1), ((i : ℝ)+1)⁻¹) / 4 := by linarith only [hh]
    _ = ∑ i ∈ Finset.range (k+1), ((i : ℝ)+1)⁻¹/4 := by rw [Finset.sum_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hb : 1 ≤ value i ^ 2 * (4*((i : ℝ)+1)) := by
        have hi : 4*(i : ℝ)+1 ≤ 4*((i : ℝ)+1) := by linarith
        exact (value_square_bound i).trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
      have hpos : 0 < 4*((i : ℝ)+1) := by positivity
      have hi : 1 / (4*((i : ℝ)+1)) ≤ value i ^ 2 := (div_le_iff₀ hpos).mpr hb
      calc
        _ = 1 / (4*((i : ℝ)+1)) := by
          have hi' : (i : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        _ ≤ _ := hi

theorem kernelValue_pos (k : ℕ) : 0 < kernelValue k :=
  lt_of_lt_of_le (div_pos (Real.log_pos (by have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
    (by norm_num)) (kernelValue_bound k)

def kernelTerm (i : ℕ) : Polynomial ℝ := C (value i) * Q (2*i)
def kernel (k : ℕ) : Polynomial ℝ := ∑ i ∈ Finset.range (k + 1), kernelTerm i

theorem kernel_eval_zero (k : ℕ) : (kernel k).eval 0 = kernelValue k := by
  simp only [kernel, eval_finsetSum, kernelTerm, eval_mul, eval_C, kernelValue, sq, value]

theorem kernel_even (k : ℕ) (x : ℝ) : (kernel k).eval (-x) = (kernel k).eval x := by
  simp only [kernel, eval_finsetSum, kernelTerm, eval_mul, eval_C, Q_even]

theorem kernel_degree_le (k : ℕ) : (kernel k).natDegree ≤ 2*k := by
  rw [kernel]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  unfold kernelTerm
  have hi' := Finset.mem_range.mp hi
  exact (natDegree_C_mul_le _ _).trans ((Q_degree_le _).trans (by omega))

def sech (x : ℝ) : ℝ := (Real.cosh x)⁻¹

theorem laplace_le_sech (x : ℝ) : weight x ≤ sech x := by
  rw [weight, sech, Real.exp_neg]
  apply inv_anti₀ (Real.cosh_pos x)
  rw [Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

theorem sech_le_two_laplace (x : ℝ) : sech x ≤ 2 * weight x := by
  rw [sech, weight, Real.exp_neg]
  have h := Real.cosh_pos x
  have he := Real.exp_pos |x|
  have ha : Real.exp |x| ≤ 2*Real.cosh x := by
    rw [Real.cosh_eq]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      linarith only [(Real.exp_pos (-x)).le]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      linarith only [(Real.exp_pos x).le]
  have hinv : Real.exp |x| / Real.cosh x ≤ 2 := (div_le_iff₀ h).mpr ha
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ he).mpr
  simpa only [div_eq_mul_inv, mul_comm (Real.cosh x)⁻¹] using hinv

theorem integrable_polynomial_sech (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * sech x) := by
  have h₀ := (integrable_polynomial_weight p).norm.const_mul 2
  have hc : Continuous sech :=
    Real.continuous_cosh.inv₀ (fun x => (Real.cosh_pos x).ne')
  refine h₀.mono' (p.continuous.mul hc).aestronglyMeasurable ?_
  filter_upwards with x
  have hx : 0 ≤ sech x := inv_nonneg.mpr (Real.cosh_pos x).le
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, abs_of_nonneg (weight_nonneg x)]
  calc
    _ ≤ |p.eval x| * (2 * weight x) :=
      mul_le_mul_of_nonneg_left (sech_le_two_laplace x) (abs_nonneg _)
    _ = _ := by ring

def inner (p q : Polynomial ℝ) : ℝ := ∫ x : ℝ, p.eval x * q.eval x * sech x

theorem inner_add_left (p q r : Polynomial ℝ) : inner (p + q) r = inner p r + inner q r := by
  have hp : Integrable (fun x : ℝ => p.eval x * r.eval x * sech x) := by
    simpa only [eval_mul] using integrable_polynomial_sech (p * r)
  have hq : Integrable (fun x : ℝ => q.eval x * r.eval x * sech x) := by
    simpa only [eval_mul] using integrable_polynomial_sech (q * r)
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

theorem normSq_le_inner (p : Polynomial ℝ) : normSq p ≤ inner p p := by
  have h := integrable_polynomial_sech (p*p)
  unfold normSq inner
  simp_rw [sq]
  apply integral_mono
  · have h' := integrable_square_weight p
    simpa only [sq] using h'
  · simpa only [eval_mul] using h
  · intro x
    exact mul_le_mul_of_nonneg_left (laplace_le_sech x) (mul_self_nonneg _)

/-- Exact normalized seed, using the Pollaczek orthogonality specialized to the sech weight. -/
theorem laplace_seed_of_sech_orthogonality
    (horth : ∀ m n : ℕ, inner (Q m) (Q n) = if m = n then Real.pi else 0)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧ p.eval 0 = 1 ∧
      (∀ x, p.eval (-x) = p.eval x) ∧ normSq p ≤ 8 * Real.pi / Real.log ((N : ℝ) + 2) := by
  let k := N/2
  have hk : 2*k ≤ N := by omega
  have hb : (N : ℝ)+2 ≤ ((k : ℝ)+2)^2 := by
    have hn : N ≤ 2*k+1 := by omega
    have hn' : (N : ℝ) ≤ 2*(k : ℝ)+1 := by exact_mod_cast hn
    nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hb' : Real.log ((N : ℝ)+2) / 8 ≤ kernelValue k := by
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith only [hl, kernelValue_bound k]
  let p := C (kernelValue k)⁻¹ * kernel k
  refine ⟨p,(natDegree_C_mul_le _ _).trans ((kernel_degree_le k).trans hk),?_,?_,?_⟩
  · simp [p, kernel_eval_zero, (kernelValue_pos k).ne']
  · intro x
    simp only [p, eval_mul, eval_C, kernel_even]
  · refine (normSq_le_inner p).trans ?_
    have hK : inner (kernel k) (kernel k) = kernelValue k * Real.pi := by
      rw [kernel, inner_sum_left, kernelValue, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [inner_sum_right]
      have hterms (j : ℕ) : inner (kernelTerm i) (kernelTerm j) =
          if i = j then value i ^2 * Real.pi else 0 := by
        rw [kernelTerm, kernelTerm, inner_const_mul_left, inner_comm (Q (2*i)),
          inner_const_mul_left, horth]
        by_cases hij : i = j
        · subst j
          simp
          ring
        · rw [if_neg hij, if_neg (show 2*j ≠ 2*i by omega), mul_zero, mul_zero]
      simp only [hterms]
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro j _ hji
        rw [if_neg hji.symm]
      · exact fun h => (h hi).elim
    have hmass : inner p p = Real.pi / kernelValue k := by
      change inner (C (kernelValue k)⁻¹ * kernel k) (C (kernelValue k)⁻¹ * kernel k) =
        Real.pi / kernelValue k
      rw [inner_const_mul_left, inner_comm (kernel k), inner_const_mul_left, hK]
      field_simp [(kernelValue_pos k).ne']
    rw [hmass]
    have hlog : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
    apply (div_le_div_iff₀ (kernelValue_pos k) hlog).mpr
    have hm := mul_le_mul_of_nonneg_left hb' Real.pi_pos.le
    linarith only [hm]

#print axioms value_square_bound
#print axioms kernelValue_bound
#print axioms laplace_seed_of_sech_orthogonality

end

end LCLaplace.Sech

end LCFreudBridge

end

section -- SechTransform

namespace LCFreudBridge


open MeasureTheory Set

namespace LCLaplace.SechTransform

noncomputable section

private def logit (x : ℝ) : ℝ := (Real.log x - Real.log (1-x)) / 2

private theorem hasDerivAt_logit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt logit (1 / (2*x*(1-x))) x := by
  have h₀ : x ≠ 0 := hx.1.ne'
  have h₁ : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hl := Real.hasDerivAt_log h₀
  have hr := (Real.hasDerivAt_log h₁).comp x ((hasDerivAt_id x).const_sub 1)
  have hder : 1 / (2*x*(1-x)) = (x⁻¹ - (1-x)⁻¹ * -1) / 2 := by
    field_simp [h₀,h₁]
    <;> ring
  rw [hder]
  exact (hl.sub hr).div_const 2

private theorem logit_inj : InjOn logit (Ioo (0 : ℝ) 1) := by
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => 1/(2*x*(1-x))) (convex_Ioo _ _)
  · exact fun x hx => (hasDerivAt_logit hx).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ioo] at hx ⊢
    exact (hasDerivAt_logit hx).hasDerivWithinAt
  · intro x hx
    simp only [interior_Ioo] at hx
    exact div_pos one_pos (mul_pos (mul_pos two_pos hx.1) (sub_pos.mpr hx.2))

private theorem logit_image : logit '' Ioo (0 : ℝ) 1 = univ := by
  apply eq_univ_of_forall
  intro y
  let e := Real.exp (2*y)
  have he : 0 < e := Real.exp_pos _
  have he1 : 0 < 1+e := by positivity
  let x := e/(1+e)
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos he he1,(div_lt_iff₀ he1).mpr (by linarith)⟩
  refine ⟨x,hx,?_⟩
  have hsub : 1-x = 1/(1+e) := by
    change 1 - e/(1+e) = _
    field_simp
    ring
  unfold logit
  rw [hsub]
  change (Real.log (e/(1+e)) - Real.log (1/(1+e))) / 2 = y
  rw [Real.log_div he.ne' he1.ne', Real.log_div one_ne_zero he1.ne', Real.log_one]
  have heLog : Real.log e = 2*y := Real.log_exp _
  rw [heLog]
  ring

private theorem exp_mul_logit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * logit x) = x^(t/2) * (1-x)^(-t/2) := by
  rw [Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos (sub_pos.mpr hx.2), ← Real.exp_add]
  congr 1
  unfold logit
  ring

private theorem integrand_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    |1/(2*x*(1-x))| • (Real.exp (t*logit x) / Real.cosh (logit x)) =
      x^((t-1)/2) * (1-x)^((-t-1)/2) := by
  let v := 1-x
  have hx₀ := hx.1
  have hv : 0 < v := sub_pos.mpr hx.2
  have hc := Real.cosh_pos (logit x)
  have hden : 0 < 2*x*v := mul_pos (mul_pos two_pos hx₀) hv
  rw [abs_of_pos (div_pos one_pos hden), smul_eq_mul]
  change (1/(2*x*v)) * (Real.exp (t*logit x) / Real.cosh (logit x)) =
    x^((t-1)/2)*v^((-t-1)/2)
  have hcosh : (2*x*v) * Real.cosh (logit x) = x^(1/2 : ℝ) * v^(1/2 : ℝ) := by
    rw [Real.cosh_eq]
    have a := exp_mul_logit hx 1
    have b := exp_mul_logit hx (-1)
    rw [one_mul] at a
    rw [neg_one_mul, neg_neg] at b
    rw [a,b]
    change (2*x*v) * ((x^(1/2 : ℝ)*v^(-1/2 : ℝ) +
      x^(-1/2 : ℝ)*v^(1/2 : ℝ))/2) = x^(1/2 : ℝ)*v^(1/2 : ℝ)
    have vstep : v * v^(-1/2 : ℝ) = v^(1/2 : ℝ) := by
      calc
        _ = v^(1 : ℝ) * v^(-1/2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hv]; norm_num
    have xstep : x * x^(-1/2 : ℝ) = x^(1/2 : ℝ) := by
      calc
        _ = x^(1 : ℝ) * x^(-1/2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx₀]; norm_num
    calc
      _ = x * x^(1/2 : ℝ) * (v * v^(-1/2 : ℝ)) +
          v * (x * x^(-1/2 : ℝ)) * v^(1/2 : ℝ) := by ring
      _ = _ := by
        rw [vstep, xstep]
        unfold v
        ring
  rw [one_div_mul_eq_div, div_div, mul_comm (Real.cosh (logit x)), hcosh]
  apply (div_eq_iff (mul_pos (Real.rpow_pos_of_pos hx₀ _) (Real.rpow_pos_of_pos hv _)).ne').mpr
  rw [exp_mul_logit hx]
  change x^(t/2)*v^(-t/2) =
    (x^((t-1)/2)*v^((-t-1)/2))*(x^(1/2 : ℝ)*v^(1/2 : ℝ))
  rw [mul_mul_mul_comm, ← Real.rpow_add hx₀, ← Real.rpow_add hv]
  congr 2 <;> ring

private theorem real_beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) :
    (∫ x in Ioo (0 : ℝ) 1, x^(a-1) * (1-x)^(b-1)) = Real.Gamma a * Real.Gamma b := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal]
  have hsum : ((a : ℂ) + (b : ℂ)) = 1 := by exact_mod_cast hab
  have hBeta := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa)
  rw [hsum, Complex.Gamma_one, div_one, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hBeta
  rw [← hBeta]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change ((x^(a-1) * (1-x)^(b-1) : ℝ) : ℂ) =
    (x : ℂ)^((a : ℂ)-1) * (1-(x : ℂ))^((b : ℂ)-1)
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

/-- The two-sided Laplace transform of the unnormalized sech weight. -/
theorem sech_laplace_transform (t : ℝ) (ht : |t| < 1) :
    (∫ x : ℝ, Real.exp (t*x) / Real.cosh x) = Real.pi / Real.cos (Real.pi*t/2) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hx => (hasDerivAt_logit hx).hasDerivWithinAt) logit_inj
    (fun x : ℝ => Real.exp (t*x) / Real.cosh x)
  rw [logit_image, setIntegral_univ] at h
  rw [h]
  let a := (t+1)/2
  let b := (1-t)/2
  have ht' := abs_lt.mp ht
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a+b = 1 := by dsimp [a,b]; ring
  have hm :
      (∫ x in Ioo (0 : ℝ) 1, |1/(2*x*(1-x))| • (Real.exp (t*logit x) / Real.cosh (logit x))) =
      ∫ x in Ioo (0 : ℝ) 1, x^(a-1) * (1-x)^(b-1) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change |1/(2*x*(1-x))| • (Real.exp (t*logit x) / Real.cosh (logit x)) =
      x^(a-1) * (1-x)^(b-1)
    rw [integrand_eq hx]
    congr 2 <;> dsimp [a,b] <;> ring
  rw [hm, real_beta_integral ha hb hab, show a = 1-b by linarith, mul_comm,
    Real.Gamma_mul_Gamma_one_sub]
  congr 1
  rw [show Real.pi*b = Real.pi/2 - Real.pi*t/2 by dsimp [b]; ring, Real.sin_pi_div_two_sub]

#print axioms sech_laplace_transform

end

end LCLaplace.SechTransform

end LCFreudBridge

end

section -- SechPolynomialTransform

namespace LCFreudBridge


open MeasureTheory Polynomial ProbabilityTheory Set Filter
open scoped NNReal

namespace LCLaplace.Sech

noncomputable section

def density (x : ℝ) : ℝ≥0 := (sech x).toNNReal
def law : Measure ℝ := volume.withDensity (fun x => density x)

theorem sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (Real.cosh_pos x)

theorem density_measurable : Measurable density := by
  unfold density sech
  fun_prop

theorem density_coe (x : ℝ) : (density x : ℝ) = sech x :=
  Real.coe_toNNReal _ (sech_pos x).le

theorem integral_law_eq (f : ℝ → ℝ) : (∫ x, f x ∂law) = ∫ x, f x * sech x := by
  rw [law, integral_withDensity_eq_integral_smul density_measurable]
  simp only [NNReal.smul_def, density_coe, smul_eq_mul]
  simp only [mul_comm]

theorem cos_pos_of_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.cos (Real.pi*t/2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]

theorem exp_integrable {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Integrable (fun x : ℝ => Real.exp (t*x)) law := by
  by_contra h
  have hz := integral_undef h
  rw [integral_law_eq] at hz
  simp_rw [sech, ← div_eq_mul_inv] at hz
  rw [SechTransform.sech_laplace_transform t (abs_lt.mpr ht)] at hz
  exact (div_pos Real.pi_pos (cos_pos_of_mem ht)).ne' hz

theorem mem_expInterior {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    t ∈ interior (integrableExpSet (id : ℝ → ℝ) law) := by
  have hsub : Ioo (-1 : ℝ) 1 ⊆ integrableExpSet (id : ℝ → ℝ) law :=
    fun _ hs => exp_integrable hs
  exact (interior_maximal hsub isOpen_Ioo) ht

def T (p : Polynomial ℝ) (t : ℝ) : ℝ := ∫ x, p.eval x * Real.exp (t*x) ∂law

theorem integrable_tilt_poly {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (t*x)) law := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hh := hp.add hq
    change Integrable (fun x : ℝ => p.eval x * Real.exp (t*x) +
      q.eval x * Real.exp (t*x)) law at hh
    simpa only [eval_add, add_mul] using hh
  | monomial n c =>
    have hb := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (mem_expInterior ht) n
    simpa only [eval_monomial, mul_assoc, id_eq] using hb.const_mul c

theorem T_add {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (p q : Polynomial ℝ) :
    T (p+q) t = T p t + T q t := by
  simp only [T, eval_add, add_mul, integral_add (integrable_tilt_poly ht p) (integrable_tilt_poly ht q)]

theorem T_sub {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (p q : Polynomial ℝ) :
    T (p-q) t = T p t - T q t := by
  simp only [T, eval_sub, sub_mul, integral_sub (integrable_tilt_poly ht p) (integrable_tilt_poly ht q)]

theorem T_C_mul (t c : ℝ) (p : Polynomial ℝ) : T (C c * p) t = c * T p t := by
  simp only [T, eval_mul, eval_C, mul_assoc, integral_const_mul]

theorem T_hasDerivAt (p : Polynomial ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (T p) (T (X*p) t) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, T_add ht]
    apply (hp.add hq).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem ht] with y hy using T_add hy p q
  | monomial n c =>
    have hh := (hasDerivAt_integral_pow_mul_exp_real (mem_expInterior ht) n).const_mul c
    have h₁ (m : ℕ) (y : ℝ) : T (monomial m c) y =
        c * (∫ x : ℝ, x^m * Real.exp (y*x) ∂law) := by
      simp only [T, eval_monomial, mul_assoc, integral_const_mul]
    have h₂ : T (X * monomial n c) t =
        c * (∫ x : ℝ, x^(n+1) * Real.exp (t*x) ∂law) := by
      rw [show (X : Polynomial ℝ) * monomial n c = monomial (n+1) c by
        rw [← monomial_one_one_eq_X, monomial_mul_monomial, one_mul, Nat.add_comm]]
      exact h₁ (n+1) t
    rw [h₂, funext (h₁ n)]
    simpa only [id_eq] using hh

def V (n : ℕ) (t : ℝ) : ℝ :=
  Real.pi / Real.cos (Real.pi*t/2) * (Real.tan (Real.pi*t/2))^n

theorem trig_derivs {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => Real.pi / Real.cos (Real.pi*y/2))
       ((Real.pi/2) * V 1 t) t ∧
    HasDerivAt (fun y => Real.tan (Real.pi*y/2))
       ((Real.pi/2) * (1 + (Real.tan (Real.pi*t/2))^2)) t := by
  have hc := (cos_pos_of_mem ht).ne'
  have hlin : HasDerivAt (fun y : ℝ => Real.pi*y/2) (Real.pi/2) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 2
  have hd : (Real.cos (Real.pi*t/2)^2)⁻¹ =
      1 + (Real.tan (Real.pi*t/2))^2 := by
    rw [← Real.inv_one_add_tan_sq hc]
    simp [inv_pow]
  constructor
  · have hh := (hasDerivAt_const t Real.pi).div (hlin.cos) hc
    have heq : (0 * Real.cos (Real.pi*t/2) -
        Real.pi * (-Real.sin (Real.pi*t/2) * (Real.pi/2))) /
          Real.cos (Real.pi*t/2)^2 = (Real.pi/2) * V 1 t := by
      rw [V, pow_one, Real.tan_eq_sin_div_cos]
      field_simp [hc]
      <;> ring
    rw [← heq]
    exact hh
  · have hh := (Real.hasDerivAt_tan hc).comp t hlin
    have he : 1 / (Real.cos (Real.pi*t/2))^2 * (Real.pi/2) =
        (Real.pi/2) * (1 + (Real.tan (Real.pi*t/2))^2) := by rw [one_div,hd,mul_comm]
    rw [← he]
    exact hh

theorem V_hasDerivAt_zero {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (V 0) ((Real.pi/2)*V 1 t) t := by
  have hf : V 0 = fun y => Real.pi / Real.cos (Real.pi*y/2) := by
    funext y
    simp [V]
  rw [hf]
  exact (trig_derivs ht).1

theorem V_hasDerivAt_succ (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (V (n+1))
      ((Real.pi/2) * (((n : ℝ)+2) * V (n+2) t + ((n : ℝ)+1) * V n t)) t := by
  obtain ⟨hs,htan⟩ := trig_derivs ht
  have h := hs.mul (htan.pow (n+1))
  have heq :
      (Real.pi/2 * V 1 t) * (Real.tan (Real.pi*t/2))^(n+1) +
      Real.pi / Real.cos (Real.pi*t/2) *
        ((n+1 : ℕ) * (Real.tan (Real.pi*t/2))^((n+1)-1) *
          ((Real.pi/2)*(1+(Real.tan (Real.pi*t/2))^2))) =
        (Real.pi/2) * (((n : ℝ)+2) * V (n+2) t + ((n : ℝ)+1) * V n t) := by
    simp only [V, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_one]
    rw [show n+2 = n+1+1 by omega]
    simp only [pow_succ]
    ring
  rw [← heq]
  exact h

theorem polynomial_transform (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    T (Q n) t = V n t := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero =>
    simp only [Q, T, eval_one, one_mul]
    rw [integral_law_eq]
    simp only [sech, ← div_eq_mul_inv, V, pow_zero, mul_one]
    exact SechTransform.sech_laplace_transform t (abs_lt.mpr ht)
  | one =>
    have hd : HasDerivAt (V 0) (T (X*Q 0) t) t := by
      apply (T_hasDerivAt (Q 0) ht).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.eventually_mem ht] with y hy
      symm
      simp only [Q, T, eval_one, one_mul]
      rw [integral_law_eq]
      simp only [sech, ← div_eq_mul_inv, V, pow_zero, mul_one]
      exact SechTransform.sech_laplace_transform y (abs_lt.mpr hy)
    have he := hd.unique (V_hasDerivAt_zero ht)
    have he' : T (X : Polynomial ℝ) t = Real.pi / 2 * V 1 t := by simpa only [Q,mul_one] using he
    rw [Q,T_C_mul,he']
    field_simp [Real.pi_pos.ne']
  | more n hn hn' =>
    have hd : HasDerivAt (V (n+1)) (T (X*Q (n+1)) t) t := by
      apply (T_hasDerivAt (Q (n+1)) ht).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.eventually_mem ht] with y hy using (hn' y hy).symm
    have he := hd.unique (V_hasDerivAt_succ n ht)
    change T (C (((n : ℝ)+2)⁻¹) *
      (C (2/Real.pi)*X*Q (n+1) - C ((n : ℝ)+1)*Q n)) t = _
    rw [T_C_mul, T_sub ht, mul_assoc (C _), T_C_mul, T_C_mul, he, hn t ht]
    have h2 : (n : ℝ)+2 ≠ 0 := by positivity
    field_simp [h2, Real.pi_pos.ne']
    <;> ring

#print axioms T_hasDerivAt
#print axioms polynomial_transform

end

end LCLaplace.Sech

end LCFreudBridge

end

section -- SechMoments

namespace LCFreudBridge


open MeasureTheory Polynomial Set Filter
open scoped Topology

namespace LCLaplace.Sech

noncomputable section

theorem T_deriv_iterated (p : Polynomial ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv k (T p) t = T (X^k * p) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ik =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (T p) =ᶠ[𝓝 t] T (X^k * p) := by
      filter_upwards [isOpen_Ioo.eventually_mem ht] with y hy using ik hy
    rw [he.deriv_eq, (T_hasDerivAt (X^k * p) ht).deriv, pow_succ', mul_assoc]

theorem V_contDiffAt_zero (n k : ℕ) : ContDiffAt ℝ k (V n) 0 := by
  have hl : ContDiffAt ℝ k (fun y : ℝ => Real.pi*y/2) 0 := by fun_prop
  have hcos : Real.cos (Real.pi*(0 : ℝ)/2) ≠ 0 := by simp
  have ht : ContDiffAt ℝ k Real.tan (Real.pi*(0 : ℝ)/2) :=
    Real.contDiffAt_tan.mpr hcos
  have hta := ht.comp (0 : ℝ) hl
  exact (contDiffAt_const.div hl.cos hcos).mul (hta.pow n)

theorem V_iterated_deriv_at_zero (k n : ℕ) (hkn : k ≤ n) :
    iteratedDeriv k (V n) 0 =
      if k = n then Real.pi * (n.factorial : ℝ) * (Real.pi/2)^n else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [V]
    | succ n => simp [V]
  | succ k ik =>
    have hpos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hkn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [iteratedDeriv_succ']
    let c := Real.pi / 2
    let a := (m : ℝ) + 2
    let b := (m : ℝ) + 1
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have he : deriv (V (m+1)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => c * (a * V (m+2) t + b * V m t) := by
      filter_upwards [isOpen_Ioo.eventually_mem h0] with t ht
      exact (V_hasDerivAt_succ m ht).deriv
    rw [he.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
    let f := fun t => a * V (m+2) t
    let g := fun t => b * V m t
    have hf : ContDiffAt ℝ k f 0 := contDiffAt_const.mul (V_contDiffAt_zero _ _)
    have hg : ContDiffAt ℝ k g 0 := contDiffAt_const.mul (V_contDiffAt_zero _ _)
    change c * iteratedDeriv k (f + g) 0 = _
    rw [iteratedDeriv_add hf hg]
    dsimp only [f,g]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
        ik (m+2) (by omega), if_neg (by omega : k ≠ m+2), ik m (by omega)]
    by_cases hkm : k = m
    · subst m
      simp only [if_pos rfl, mul_zero, zero_add, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, pow_succ]
      dsimp [b,c]
      ring
    · rw [if_neg hkm, if_neg (by omega : k+1 ≠ m+1)]
      ring

theorem triangular_moments (k n : ℕ) (hkn : k ≤ n) :
    inner (Q n) (X^k) =
      if k = n then Real.pi * (n.factorial : ℝ) * (Real.pi/2)^n else 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have he : T (Q n) =ᶠ[𝓝 (0 : ℝ)] V n := by
    filter_upwards [isOpen_Ioo.eventually_mem h0] with t ht using polynomial_transform n t ht
  have h := he.iteratedDeriv_eq k
  rw [T_deriv_iterated _ _ h0, V_iterated_deriv_at_zero k n hkn] at h
  rw [← h, T, integral_law_eq]
  simp only [zero_mul, Real.exp_zero, mul_one, inner, eval_mul, mul_comm ((Q n).eval _)]

theorem strictly_subdiagonal_moments (n k : ℕ) (hkn : k < n) :
    inner (Q n) (X^k) = 0 := by
  rw [triangular_moments k n hkn.le, if_neg hkn.ne]

theorem diagonal_moments (n : ℕ) :
    inner (Q n) (X^n) = Real.pi * (n.factorial : ℝ) * (Real.pi/2)^n := by
  rw [triangular_moments n n le_rfl, if_pos rfl]

#print axioms strictly_subdiagonal_moments
#print axioms diagonal_moments

end

end LCLaplace.Sech

end LCFreudBridge

end

section -- LaplaceOrthogonalMoments

namespace LCFreudBridge


open Polynomial
open scoped BigOperators

namespace LCLaplace.Sech

theorem Q_top_coeff (n : ℕ) : (Q n).coeff n = (2 / Real.pi) ^ n / (n.factorial : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => simp [Q]
  | more n _ hn =>
    change (C (((n : ℝ)+2)⁻¹) *
        (C (2/Real.pi) * X * Q (n+1) - C ((n:ℝ)+1) * Q n)).coeff (n+2) = _
    rw [coeff_C_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt ((Q_degree_le n).trans_lt (by omega)), mul_zero, sub_zero, hn]
    have hfact : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n+1).factorial : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.factorial_succ (n+1))
      push_cast at h
      convert h using 1 <;> ring
    have hn₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    have hf : ((n+1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n+1))
    calc
      _ = ((2 / Real.pi) ^ (n+1) * (2 / Real.pi)) /
           (((n : ℝ)+2) * ((n+1).factorial : ℝ)) := by
        field_simp [hn₂,hf,Real.pi_pos.ne'] <;> ring
      _ = _ := by rw [← pow_succ, ← hfact]

theorem inner_Q_eq_top_moment (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ n)
    (h : ∀ k, k < n → inner (Q n) (X ^ k) = 0) :
    inner (Q n) p = p.coeff n * inner (Q n) (X ^ n) := by
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' (n := n+1) (by omega)]
  rw [inner_sum_right]
  have one (k : ℕ) :
      inner (Q n) (C (p.coeff k) * X ^ k) = p.coeff k * inner (Q n) (X ^ k) := by
    rw [inner_comm (Q n), inner_const_mul_left, inner_comm (X ^ k)]
  simp only [one]
  rw [Finset.sum_eq_single n]
  · intro k hk hkn
    rw [h k (by have := Finset.mem_range.mp hk; omega), mul_zero]
  · simp

theorem sech_Q_orthogonality_from_moments
    (hvanish : ∀ n k : ℕ, k < n → inner (Q n) (X ^ k) = 0)
    (hdiag : ∀ n : ℕ,
      inner (Q n) (X ^ n) = Real.pi * (n.factorial : ℝ) * (Real.pi/2)^n) :
    ∀ m n : ℕ, inner (Q m) (Q n) = if m = n then Real.pi else 0 := by
  intro m n
  rcases lt_trichotomy m n with h | h | h
  · rw [if_neg h.ne, inner_comm (Q m),
      inner_Q_eq_top_moment n (Q m) ((Q_degree_le m).trans h.le) (hvanish n),
      coeff_eq_zero_of_natDegree_lt ((Q_degree_le m).trans_lt h), zero_mul]
  · subst n
    rw [if_pos rfl, inner_Q_eq_top_moment m (Q m) (Q_degree_le m) (hvanish m), Q_top_coeff, hdiag]
    have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    calc
      _ = Real.pi * ((2 / Real.pi)^m * (Real.pi / 2)^m) := by field_simp [hf]
      _ = Real.pi := by
        rw [← mul_pow, show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_pos.ne'], one_pow, mul_one]
  · rw [if_neg h.ne', inner_Q_eq_top_moment m (Q n) ((Q_degree_le n).trans h.le) (hvanish m),
      coeff_eq_zero_of_natDegree_lt ((Q_degree_le n).trans_lt h), zero_mul]

#print axioms sech_Q_orthogonality_from_moments
end LCLaplace.Sech

end LCFreudBridge

end

section -- SourceMajorant

namespace LCAntiConc

open MeasureTheory

/-- **Lemma 4.11** (Univariate majorant). There are universal constants `C, δ₀ > 0` such that for
every `0 < a ≤ 1`, `0 < δ < δ₀`, and each of the weights `w(t) = e^{-a|t|}` and `w(t) = e^{-at²}`,
there is an even polynomial `q` which is the square of an even polynomial and satisfies
`q(t) ≥ 0` (`t ∈ ℝ`), `q(t) ≥ 1` (`|t| ≤ δ`) (4.22), `∫_ℝ q w ≤ O(δ)` and
`|q^{(r)}(t)| ≤ O(δ^{-r} w(t)^{-1})` (`t ∈ ℝ`, `r ∈ {0, 1, 2}`) (4.23). Its degree is
`m ≤ exp(C/(aδ))` for the Laplace weight and `m ≤ C/(aδ²)` for the Gaussian weight.

Tiegel, *Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions*,
STOC 2027 submission (manuscript sha256 7164444e…), Lemma 4.11, p.28 (PDF p.30); restated p.47 (PDF p.49).

**Formalization Note** One universal constant `C` serves every `O(·)` and both degree bounds; it
and `δ₀` come before `a` and `δ`. The two weights give the two conjuncts. -/
def lemma_4_11_statement : Prop :=
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * |t|) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * |t|))⁻¹) ∧
        (q.natDegree : ℝ) ≤ Real.exp (C / (a * δ))) ∧
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2))

end LCAntiConc

end

section -- LaplaceSeedOnly


open MeasureTheory Polynomial

namespace LCMajorant

/-- The only remaining input is the unit-Laplace normalized even seed bound. -/
def LaplaceEvenSeed : Prop :=
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧ p.eval 0 = 1 ∧
        (∀ x, p.eval (-x) = p.eval x) ∧
        (∫ x, p.eval x ^ 2 * Real.exp (-|x|)) ≤ A / Real.log ((N : ℝ) + 2)

theorem laplace_estimates_of_seed (h : LaplaceEvenSeed) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, 2 ≤ N → Even N →
      WeightedEstimates (fun t : ℝ => Real.exp (-|t|)) N (Real.log ((N : ℝ) + 2)) A := by
  obtain ⟨C, hC, hseed⟩ := h
  let D := LCLaplace.derivativeConstant
  let E := 72 * (D+1)
  let A := max C (max D E)
  have hCA : C ≤ A := le_max_left _ _
  have hDA : D ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hEA : E ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hD : 0 ≤ D := zero_le_one.trans LCLaplace.derivativeConstant_one_le
  refine ⟨A, hC.trans hCA, ?_⟩
  intro N hN _
  have hB : 0 ≤ Real.log ((N : ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hderiv := LCLaplace.weighted_derivative_log N hN
  constructor
  · obtain ⟨p, hdeg, h0, heven, hm⟩ := hseed N hN
    exact ⟨p,hdeg,h0,heven,hm.trans (div_le_div_of_nonneg_right hCA hB)⟩
  · intro p hp t
    refine (LCLaplaceEval.logarithmic_evaluation_of_derivative N hN D hD hderiv p hp t).trans ?_
    have hn : 0 ≤ ∫ x, p.eval x ^ 2 * Real.exp (-|x|) :=
      integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEA hB) hn
  · intro R hR M hM t
    have hM0 : 0 ≤ M := (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)).trans (hM 0)
    exact (hderiv R hR M hM t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDA hB) hM0)

theorem lemma_4_11_of_laplace_seed (h : LaplaceEvenSeed) : LCAntiConc.lemma_4_11_statement := by
  obtain ⟨A, hA, hest⟩ := laplace_estimates_of_seed h
  exact majorant_if_laplace A hA hest LogConcaveGaussian.lemma_4_11_gaussian

#print axioms lemma_4_11_of_laplace_seed
end LCMajorant

end

section -- CompleteSeed


open MeasureTheory Polynomial

namespace LCMajorant

theorem complete_laplace_seed : LaplaceEvenSeed := by
  let A := 1 + 8 * Real.pi
  have hA : 1 ≤ A := by dsimp [A]; linarith [Real.pi_pos]
  let orth := LCFreudBridge.LCLaplace.Sech.sech_Q_orthogonality_from_moments
    LCFreudBridge.LCLaplace.Sech.strictly_subdiagonal_moments
    LCFreudBridge.LCLaplace.Sech.diagonal_moments
  refine ⟨A, hA, ?_⟩
  intro N hN
  obtain ⟨p,hP,h0,he,hMass⟩ :=
    LCFreudBridge.LCLaplace.Sech.laplace_seed_of_sech_orthogonality orth N hN
  have hlog : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hC : 8 * Real.pi ≤ A := by dsimp [A]; linarith
  exact ⟨p,hP,h0,he,hMass.trans (div_le_div_of_nonneg_right hC hlog)⟩

theorem lemma_4_11_verified : LCAntiConc.lemma_4_11_statement :=
  lemma_4_11_of_laplace_seed complete_laplace_seed

end LCMajorant

end

namespace LCAntiConc

open MeasureTheory

/-- **Lemma 4.11** (Univariate majorant). There are universal constants `C, δ₀ > 0` such that for
every `0 < a ≤ 1`, `0 < δ < δ₀`, and each of the weights `w(t) = e^{-a|t|}` and `w(t) = e^{-at²}`,
there is an even polynomial `q` which is the square of an even polynomial and satisfies
`q(t) ≥ 0` (`t ∈ ℝ`), `q(t) ≥ 1` (`|t| ≤ δ`) (4.22), `∫_ℝ q w ≤ O(δ)` and
`|q^{(r)}(t)| ≤ O(δ^{-r} w(t)^{-1})` (`t ∈ ℝ`, `r ∈ {0, 1, 2}`) (4.23). Its degree is
`m ≤ exp(C/(aδ))` for the Laplace weight and `m ≤ C/(aδ²)` for the Gaussian weight.

Tiegel, *Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions*,
STOC 2027 submission (manuscript sha256 7164444e…), Lemma 4.11, p.28 (PDF p.30); restated p.47 (PDF p.49).

**Formalization Note** One universal constant `C` serves every `O(·)` and both degree bounds; it
and `δ₀` come before `a` and `δ`. The two weights give the two conjuncts. -/
theorem _root_.solution :
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * |t|) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * |t|))⁻¹) ∧
        (q.natDegree : ℝ) ≤ Real.exp (C / (a * δ))) ∧
      (∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2)) := LCMajorant.lemma_4_11_verified

end LCAntiConc
