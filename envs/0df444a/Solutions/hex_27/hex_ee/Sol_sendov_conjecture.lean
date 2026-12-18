-- Prove2me | solution 1 for sendov_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T11:04:42.78446+00:00
-- url     : https://prove2.me/submissions/dd526a8f-b6ed-4818-a689-ec49232b8e61

import Mathlib

import Mathlib

/-!
# Sendov's theorem

The interior argument below is adapted from Jorge A. Borrego-Morell,
*An Elementary Proof of Sendov's Conjecture via the Polar–Origin Inequalities*,
arXiv:2611.37234, and his Apache-2.0 Lean formalization
https://github.com/jbmorell/SendovProof/tree/e56b00e15def786c394a85765f48c77ed3e23af0.
Changes: combined the ten proof modules, ported to Lean 4.33.1, and extended
the strict interior result to the closed disk by dilation.

The scalar argument bounds a weighted integral at the origin and compares
it to the constraint at the reflected root. The polynomial argument derives
both constraints from the same reciprocal critical-point coordinates.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace SendovProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## The quartic polar integral -/

theorem affine_quartic_integral (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (a + b * t)^4) =
      a^4 + 2*a^3*b + 2*a^2*b^2 + a*b^3 + b^4/5 := by
  let F : ℝ → ℝ := fun t =>
    a^4*t + (2*a^3*b)*t^2 + (2*a^2*b^2)*t^3 +
      (a*b^3)*t^4 + (b^4/5)*t^5
  have hd (t : ℝ) : HasDerivAt F ((a + b*t)^4) t := by
    have h : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have h1 := h.const_mul (a^4)
    have h2 := (h.pow 2).const_mul (2*a^3*b)
    have h3 := (h.pow 3).const_mul (2*a^2*b^2)
    have h4 := (h.pow 4).const_mul (a*b^3)
    have h5 := (h.pow 5).const_mul (b^4/5)
    unfold F
    convert! ((((h1.add h2).add h3).add h4).add h5) using 1
    ring
  have hc : Continuous (fun t : ℝ => (a + b*t)^4) := by fun_prop
  have hi : (∫ t in (0 : ℝ)..1, (a + b*t)^4) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [hi]
  dsimp [F]
  ring

/-- Exact quartic identity from the small-degree part of the manuscript. -/
theorem quartic_polar_identity (a : ℝ) :
    1 - (∫ t in (0 : ℝ)..1, (a + (1-a^2)*t)^4) =
      (1-a)^3/5 * (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5) := by
  rw [affine_quartic_integral]
  ring

theorem quartic_polar_lt_one (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (∫ t in (0 : ℝ)..1, (a + (1-a^2)*t)^4) < 1 := by
  have h1 : 0 < 1-a := sub_pos.mpr ha1
  have hpoly : 0 < (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5 : ℝ) := by
    rw [show (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5 : ℝ) =
      4 + 5*a + 3*a^2*(1-a) + 2*a*(1-a)*(1+a+a^2) + a^5 by ring]
    positivity
  have hpos : 0 < (1-a)^3/5 *
      (4 + 7*a + 3*a^2 - 3*a^3 - 2*a^4 + a^5) :=
    mul_pos (by positivity) hpoly
  linarith only [quartic_polar_identity a, hpos]

/-! ## Binomial weights and their first moment -/

def binWeight (N i : ℕ) (r : ℝ) : ℝ :=
  (N.choose i : ℝ) * r^i * (1-r)^(N-i)

private theorem binWeight_nonneg (N i : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ binWeight N i r := by
  have hδ : 0 ≤ 1-r := sub_nonneg.mpr hr1
  unfold binWeight
  positivity

theorem binWeight_sum (N : ℕ) (r : ℝ) :
    (∑ i ∈ Finset.range (N+1), binWeight N i r) = 1 := by
  calc
    _ = ∑ i ∈ Finset.range (N+1), r^i * (1-r)^(N-i) * (N.choose i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold binWeight
      ring
    _ = (r + (1-r))^N := (add_pow r (1-r) N).symm
    _ = 1 := by rw [show r+(1-r) = (1 : ℝ) by ring, one_pow]

def failureWeight (N i : ℕ) (r : ℝ) : ℝ :=
  (((N-i : ℕ) : ℝ) / (N : ℝ)) * binWeight N i r

private theorem failureWeight_nonneg (N i : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ failureWeight N i r := by
  unfold failureWeight
  exact mul_nonneg (by positivity) (binWeight_nonneg N i r hr0 hr1)

/-- The binomial first moment, divided by the number of trials. -/
theorem failureWeight_sum_succ (n : ℕ) (r : ℝ) :
    (∑ i ∈ Finset.range (n+2), failureWeight (n+1) i r) = 1-r := by
  rw [Finset.sum_range_succ (fun i => failureWeight (n+1) i r) (n+1)]
  have hlast : failureWeight (n+1) (n+1) r = 0 := by
    simp [failureWeight]
  rw [hlast, add_zero]
  calc
    _ = ∑ i ∈ Finset.range (n+1), (1-r) * binWeight n i r := by
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ n := by
        have h := Finset.mem_range.mp hi
        omega
      have hchoose : (n.choose i : ℝ) * ((n+1 : ℕ) : ℝ) =
          ((n+1).choose i : ℝ) * ((n+1-i : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul_succ_eq n i
      have hnz : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcoeff : ((n+1-i : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ) *
          ((n+1).choose i : ℝ) = (n.choose i : ℝ) := by
        push_cast at hchoose
        field_simp [hnz]
        push_cast
        nlinarith only [hchoose]
      have hpow : (1-r)^(n+1-i) = (1-r)^(n-i) * (1-r) := by
        rw [show n+1-i = (n-i)+1 by omega, pow_succ]
      unfold failureWeight binWeight
      calc
        _ = ((((n+1-i : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) *
              ((n+1).choose i : ℝ)) * r^i * (1-r)^(n+1-i) := by ring
        _ = (1-r) * ((n.choose i : ℝ)*r^i*(1-r)^(n-i)) := by
          rw [hcoeff, hpow]
          ring
    _ = 1-r := by rw [← Finset.mul_sum, binWeight_sum, mul_one]

private theorem shift_two_sum_le (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ Finset.range (k+1), f (i+2)) ≤
      ∑ i ∈ Finset.range (k+3), f i := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range 2, f i :=
    Finset.sum_nonneg (fun i _ => hf i)
  calc
    _ = ∑ i ∈ Finset.range (k+1), f (2+i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_comm i 2]
    _ ≤ (∑ i ∈ Finset.range 2, f i) +
         ∑ i ∈ Finset.range (k+1), f (2+i) := by linarith only [hsum]
    _ = ∑ i ∈ Finset.range (k+3), f i := by
      have h := (Finset.sum_range_add f 2 (k+1)).symm
      simpa only [show 2+(k+1) = k+3 by omega] using h

private theorem choose_two_real (n : ℕ) (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ)*((n : ℝ)-1)/2 := by
  have h : (n.choose 2 : ℝ)*2 = (n.choose 1 : ℝ)*((n-1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right, Nat.cast_sub hn, Nat.cast_one] at h
  nlinarith only [h]

private theorem choose_three_real (n : ℕ) (hn : 2 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)/6 := by
  have h : (n.choose 3 : ℝ)*3 = (n.choose 2 : ℝ)*((n-2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 2
  rw [Nat.cast_sub hn, choose_two_real n (by omega)] at h
  norm_num at h
  nlinarith only [h]

/-! ## The exceptional binomial term

Completing the square bounds the exceptional binomial weight by its
neighbors, W₂ ≤ W₁ + W₃.
-/

theorem quadratic_binomial_term_le_one (k : ℕ) (r : ℝ)
    (hk : 2 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (k : ℝ)*((k : ℝ)+1)*r^2*(1-r)^(k-1) ≤ 1 := by
  have hδ : 0 ≤ 1-r := sub_nonneg.mpr hr1
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : binWeight (k+1) 1 r = ((k : ℝ)+1)*r*(1-r)^k := by
    simp [binWeight]
  have h2 : binWeight (k+1) 2 r =
      ((k : ℝ)+1)*(k : ℝ)/2*r^2*(1-r)^(k-1) := by
    unfold binWeight
    rw [choose_two_real (k+1) (by omega), show k+1-2 = k-1 by omega]
    push_cast
    ring
  have h3 : binWeight (k+1) 3 r =
      ((k : ℝ)+1)*(k : ℝ)*((k : ℝ)-1)/6*r^3*(1-r)^(k-2) := by
    unfold binWeight
    rw [choose_three_real (k+1) (by omega), show k+1-3 = k-2 by omega]
    push_cast
    ring
  have hpow1 : (1-r)^(k-1) = (1-r)^(k-2)*(1-r) := by
    rw [← pow_succ, show k-2+1 = k-1 by omega]
  have hpow2 : (1-r)^k = (1-r)^(k-2)*(1-r)^2 := by
    rw [← pow_add, show k-2+2 = k by omega]
  have hcoef : 0 ≤ (k : ℝ)*(5*(k : ℝ)-8)/48 := by
    exact div_nonneg (mul_nonneg (by positivity) (by linarith only [hkR])) (by norm_num)
  have hbracket : 0 ≤ (1-r)^2 - (k : ℝ)/2*r*(1-r) +
      (k : ℝ)*((k : ℝ)-1)/6*r^2 := by
    rw [show (1-r)^2 - (k : ℝ)/2*r*(1-r) + (k : ℝ)*((k : ℝ)-1)/6*r^2 =
      ((1-r)-(k : ℝ)*r/4)^2 + ((k : ℝ)*(5*(k : ℝ)-8)/48)*r^2 by ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hcoef (sq_nonneg _))
  have hdiff : 0 ≤ binWeight (k+1) 1 r + binWeight (k+1) 3 r -
      binWeight (k+1) 2 r := by
    calc
      0 ≤ (((k : ℝ)+1)*r*(1-r)^(k-2)) *
          ((1-r)^2 - (k : ℝ)/2*r*(1-r) + (k : ℝ)*((k : ℝ)-1)/6*r^2) :=
        mul_nonneg (by positivity) hbracket
      _ = _ := by
        rw [h1, h2, h3, hpow1, hpow2]
        ring
  have hsub : Finset.range 4 ⊆ Finset.range (k+2) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  have hs : (∑ i ∈ Finset.range 4, binWeight (k+1) i r) ≤
        ∑ i ∈ Finset.range (k+2), binWeight (k+1) i r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => binWeight_nonneg (k+1) i r hr0 hr1)
  rw [binWeight_sum (k+1) r] at hs
  have hsum4 : binWeight (k+1) 0 r + binWeight (k+1) 1 r +
        binWeight (k+1) 2 r + binWeight (k+1) 3 r ≤ 1 := by
    simpa [Finset.sum_range_succ] using hs
  have hz := binWeight_nonneg (k+1) 0 r hr0 hr1
  have hw2 : 2*binWeight (k+1) 2 r ≤ 1 := by
    linarith only [hdiff, hsum4, hz]
  rw [h2] at hw2
  nlinarith only [hw2]

/-! ## Exact normalized binomial integral -/

private theorem unit_integral_nat_pow (j : ℕ) :
    (∫ y in (0 : ℝ)..1, y^j) = 1/((j : ℝ)+1) := by
  simp [integral_pow]

theorem weighted_monomial_integral (i : ℕ) :
    (∫ y in (0 : ℝ)..1, (1-y)*y^(2*i)) =
      1/((2*(i : ℝ)+1)*(2*(i : ℝ)+2)) := by
  have hfun : (fun y : ℝ => (1-y)*y^(2*i)) =
      fun y : ℝ => y^(2*i) - y^(2*i+1) := by
    funext y
    rw [pow_succ]
    ring
  have hf : IntervalIntegrable (fun y : ℝ => y^(2*i)) volume 0 1 :=
    (show Continuous (fun y : ℝ => y^(2*i)) by fun_prop).intervalIntegrable 0 1
  have hg : IntervalIntegrable (fun y : ℝ => y^(2*i+1)) volume 0 1 :=
    (show Continuous (fun y : ℝ => y^(2*i+1)) by fun_prop).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_sub hf hg,
      unit_integral_nat_pow, unit_integral_nat_pow]
  push_cast
  have h1 : 2*(i : ℝ)+1 ≠ 0 := by positivity
  have h2 : 2*(i : ℝ)+2 ≠ 0 := by positivity
  have h2' : 2*(i : ℝ)+1+1 ≠ 0 := by positivity
  field_simp [h1, h2, h2']
  ring

theorem weighted_binomial_integral (k : ℕ) (r : ℝ) :
    (∫ y in (0 : ℝ)..1, (1-y)*((1-r)+r*y^2)^k) =
      ∑ i ∈ Finset.range (k+1),
        binWeight k i r/((2*(i : ℝ)+1)*(2*(i : ℝ)+2)) := by
  have hfun : (fun y : ℝ => (1-y)*((1-r)+r*y^2)^k) =
      fun y : ℝ => ∑ i ∈ Finset.range (k+1),
        binWeight k i r * ((1-y)*y^(2*i)) := by
    funext y
    rw [add_comm (1-r) (r*y^2), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold binWeight
    rw [mul_pow, ← pow_mul y 2 i]
    ring
  have hf : ∀ i ∈ Finset.range (k+1), IntervalIntegrable
      (fun y : ℝ => binWeight k i r * ((1-y)*y^(2*i))) volume 0 1 := by
    intro i _
    exact (show Continuous (fun y : ℝ => binWeight k i r * ((1-y)*y^(2*i)))
      by fun_prop).intervalIntegrable 0 1
  calc
    _ = ∑ i ∈ Finset.range (k+1),
        ∫ y in (0 : ℝ)..1, binWeight k i r * ((1-y)*y^(2*i)) := by
      rw [hfun]
      exact intervalIntegral.integral_finsetSum hf
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul, weighted_monomial_integral]
      ring

/-! ## Reindexing the odd moment -/

private theorem choose_step (n i : ℕ) (hi : i ≤ n) :
    ((n+1).choose (i+1) : ℝ)*((i : ℝ)+1) =
      (n.choose i : ℝ)*((n : ℝ)+1) := by
  have h1 : ((n+1).choose (i+1) : ℝ) =
      (n.choose i : ℝ) + (n.choose (i+1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ n i
  have h2 : (n.choose (i+1) : ℝ)*((i : ℝ)+1) =
      (n.choose i : ℝ)*((n-i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [Nat.cast_sub hi] at h2
  rw [h1]
  nlinarith only [h2]

private theorem choose_shift_two (k i : ℕ) (hi : i ≤ k) :
    ((k+2).choose (i+2) : ℝ)*((i : ℝ)+1)*((i : ℝ)+2) =
      (k.choose i : ℝ)*((k : ℝ)+1)*((k : ℝ)+2) := by
  have h1 := choose_step k i hi
  have h2 := choose_step (k+1) (i+1) (by omega)
  push_cast at h2
  have h2' : ((k+2).choose (i+2) : ℝ)*((i : ℝ)+2) =
      ((k+1).choose (i+1) : ℝ)*((k : ℝ)+2) := by nlinarith only [h2]
  calc
    _ = (((k+2).choose (i+2) : ℝ)*((i : ℝ)+2))*((i : ℝ)+1) := by ring
    _ = (((k+1).choose (i+1) : ℝ)*((k : ℝ)+2))*((i : ℝ)+1) := by rw [h2']
    _ = (((k+1).choose (i+1) : ℝ)*((i : ℝ)+1))*((k : ℝ)+2) := by ring
    _ = _ := by rw [h1]

def oddFactor (k i : ℕ) : ℝ :=
  ((2*(k : ℝ)+1)*((i : ℝ)+2))/((2*(i : ℝ)+1)*((k : ℝ)+2))

private theorem odd_coefficient_eq (k i : ℕ) (hi : i ≤ k) :
    (2*(k : ℝ)+1)*(2*(k : ℝ)+2)*(k.choose i : ℝ)/
        ((2*(i : ℝ)+1)*(2*(i : ℝ)+2)) =
      oddFactor k i * ((k+2).choose (i+2) : ℝ) := by
  have hd1 : (i : ℝ)+1 ≠ 0 := by positivity
  have hd2 : (k : ℝ)+2 ≠ 0 := by positivity
  have hd3 : 2*(i : ℝ)+1 ≠ 0 := by positivity
  have hd4 : 2*(i : ℝ)+2 ≠ 0 := by positivity
  have hr : (k.choose i : ℝ)*((k : ℝ)+1)/((i : ℝ)+1) =
      ((k+2).choose (i+2) : ℝ)*((i : ℝ)+2)/((k : ℝ)+2) := by
    field_simp [hd1, hd2]
    nlinarith only [choose_shift_two k i hi]
  calc
    _ = ((2*(k : ℝ)+1)/(2*(i : ℝ)+1)) *
        ((k.choose i : ℝ)*((k : ℝ)+1)/((i : ℝ)+1)) := by
      field_simp [hd1, hd3, hd4]
    _ = ((2*(k : ℝ)+1)/(2*(i : ℝ)+1)) *
        (((k+2).choose (i+2) : ℝ)*((i : ℝ)+2)/((k : ℝ)+2)) := by rw [hr]
    _ = _ := by
      unfold oddFactor
      field_simp [hd2, hd3]

private theorem oddFactor_expansion (k i : ℕ) :
    oddFactor k i = 1 + 3*((k : ℝ)-(i : ℝ))/
      ((2*(i : ℝ)+1)*((k : ℝ)+2)) := by
  unfold oddFactor
  have h1 : 2*(i : ℝ)+1 ≠ 0 := by positivity
  have h2 : (k : ℝ)+2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private theorem oddFactor_le (k i : ℕ) (hi : i ≤ k) :
    oddFactor k i ≤ 1 + ((k : ℝ)-(i : ℝ))/((k : ℝ)+2) +
      (if i = 0 then 2*(k : ℝ)/((k : ℝ)+2) else 0) := by
  rw [oddFactor_expansion]
  have hd : (k : ℝ)+2 ≠ 0 := by positivity
  by_cases h0 : i = 0
  · rw [if_pos h0, h0]
    apply le_of_eq
    norm_num
    field_simp [hd]
    ring
  · simp only [if_neg h0, add_zero]
    have hiN : 1 ≤ i := by omega
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiN
    have hki : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
    have hnum : 3*((k : ℝ)-(i : ℝ)) ≤
        (2*(i : ℝ)+1)*((k : ℝ)-(i : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hiR]) (sub_nonneg.mpr hki)
    have hden : 0 < (2*(i : ℝ)+1)*((k : ℝ)+2) := by positivity
    have hden1 : 2*(i : ℝ)+1 ≠ 0 := by positivity
    have hfrac : 3*((k : ℝ)-(i : ℝ))/((2*(i : ℝ)+1)*((k : ℝ)+2)) ≤
        ((k : ℝ)-(i : ℝ))/((k : ℝ)+2) := by
      calc
        _ ≤ ((2*(i : ℝ)+1)*((k : ℝ)-(i : ℝ)))/
            ((2*(i : ℝ)+1)*((k : ℝ)+2)) :=
          div_le_div_of_nonneg_right hnum hden.le
        _ = _ := by field_simp [hd, hden1]
    exact add_le_add_right hfrac 1

/-- `r L_(2k+1)` written after the substitution `y = 1-v/x`. -/
def oddNormalizedMoment (k : ℕ) (r : ℝ) : ℝ :=
  r^2*(2*(k : ℝ)+1)*(2*(k : ℝ)+2) *
    (∫ y in (0 : ℝ)..1, (1-y)*((1-r)+r*y^2)^k)

theorem oddNormalizedMoment_eq (k : ℕ) (r : ℝ) :
    oddNormalizedMoment k r =
      ∑ i ∈ Finset.range (k+1), oddFactor k i * binWeight (k+2) (i+2) r := by
  unfold oddNormalizedMoment
  rw [weighted_binomial_integral, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ k := by
    have h := Finset.mem_range.mp hi
    omega
  calc
    _ = ((2*(k : ℝ)+1)*(2*(k : ℝ)+2)*(k.choose i : ℝ)/
          ((2*(i : ℝ)+1)*(2*(i : ℝ)+2))) * (r^(i+2)*(1-r)^(k-i)) := by
      unfold binWeight
      rw [pow_add r i 2]
      ring
    _ = _ := by
      rw [odd_coefficient_eq k i hile]
      unfold binWeight
      rw [show k+2-(i+2) = k-i by omega]
      ring

/-- Uniform odd-degree bound, for every `k ≥ 2` and `0 ≤ r ≤ 1`. -/
theorem oddNormalizedMoment_le (k : ℕ) (r : ℝ)
    (hk : 2 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    oddNormalizedMoment k r ≤ 1 + 2*(1-r) := by
  rw [oddNormalizedMoment_eq]
  let W : ℕ → ℝ := fun i => binWeight (k+2) i r
  let V : ℕ → ℝ := fun i => failureWeight (k+2) i r
  let extra : ℕ → ℝ := fun i =>
    (if i = 0 then 2*(k : ℝ)/((k : ℝ)+2) else 0) * W (i+2)
  have hwn : ∀ i, 0 ≤ W i := fun i => binWeight_nonneg (k+2) i r hr0 hr1
  have hvn : ∀ i, 0 ≤ V i := fun i => failureWeight_nonneg (k+2) i r hr0 hr1
  have hws : (∑ i ∈ Finset.range (k+3), W i) = 1 := binWeight_sum (k+2) r
  have hvs : (∑ i ∈ Finset.range (k+3), V i) = 1-r := failureWeight_sum_succ (k+1) r
  have hw : (∑ i ∈ Finset.range (k+1), W (i+2)) ≤ 1 := by
    have h := shift_two_sum_le k W hwn
    rw [hws] at h
    exact h
  have hv : (∑ i ∈ Finset.range (k+1), V (i+2)) ≤ 1-r := by
    have h := shift_two_sum_le k V hvn
    rw [hvs] at h
    exact h
  have he : (∑ i ∈ Finset.range (k+1), extra i) =
      (2*(k : ℝ)/((k : ℝ)+2)) * W 2 := by
    classical
    have h0 : (0 : ℕ) ∈ Finset.range (k+1) := by simp
    have hothers : ∀ i ∈ Finset.range (k+1), i ≠ 0 → extra i = 0 := by
      intro i _ hi
      simp [extra, hi]
    calc
      _ = extra 0 := Finset.sum_eq_single 0 hothers (fun h => (h h0).elim)
      _ = _ := by simp [extra]
  have hExtra : (2*(k : ℝ)/((k : ℝ)+2)) * W 2 =
      (k : ℝ)*((k : ℝ)+1)*r^2*(1-r)^k := by
    dsimp [W, binWeight]
    rw [choose_two_real (k+2) (by omega), show k+2-2 = k by omega]
    push_cast
    have hd : (k : ℝ)+2 ≠ 0 := by positivity
    field_simp [hd]
    ring
  have hδ : 0 ≤ 1-r := sub_nonneg.mpr hr1
  have hpow : (1-r)^k = (1-r)^(k-1)*(1-r) := by
    rw [← pow_succ, show k-1+1 = k by omega]
  have heBound : (2*(k : ℝ)/((k : ℝ)+2)) * W 2 ≤ 1-r := by
    rw [hExtra, hpow]
    calc
      _ = ((k : ℝ)*((k : ℝ)+1)*r^2*(1-r)^(k-1))*(1-r) := by ring
      _ ≤ 1*(1-r) := mul_le_mul_of_nonneg_right
        (quadratic_binomial_term_le_one k r hk hr0 hr1) hδ
      _ = _ := by ring
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      oddFactor k i * W (i+2) ≤ W (i+2) + V (i+2) + extra i := by
    have hile : i ≤ k := by
      have h := Finset.mem_range.mp hi
      omega
    have hV : V (i+2) = ((k : ℝ)-(i : ℝ))/((k : ℝ)+2)*W (i+2) := by
      dsimp [V, W, failureWeight]
      rw [show k+2-(i+2) = k-i by omega, Nat.cast_sub hile]
      push_cast
      norm_num
    calc
      _ ≤ (1 + ((k : ℝ)-(i : ℝ))/((k : ℝ)+2) +
          (if i=0 then 2*(k : ℝ)/((k : ℝ)+2) else 0))*W (i+2) :=
        mul_le_mul_of_nonneg_right (oddFactor_le k i hile) (hwn (i+2))
      _ = _ := by rw [hV]; dsimp [extra]; ring
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (W (i+2) + V (i+2) + extra i) := by
      exact Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (k+1), W (i+2)) +
        (∑ i ∈ Finset.range (k+1), V (i+2)) +
        (2*(k : ℝ)/((k : ℝ)+2))*W 2 := by
      simp only [Finset.sum_add_distrib, he]
    _ ≤ 1+2*(1-r) := by linarith only [hw, hv, heBound]

/-! ## Even degrees: interpolate the excess over the baseline at `r = 1`. -/

def momentExponent (m : ℝ) : ℝ := (m-1)/2

def momentFactor (m : ℝ) : ℝ := m*(m+1)

def evenFactor (m : ℝ) : ℝ := Real.sqrt ((m^2-1)/(m^2-4))

def momentQuad (r y : ℝ) : ℝ := (1-r)+r*y^2

private theorem factor_nonneg (m : ℝ) (hm : 0 ≤ m) : 0 ≤ momentFactor m := by
  unfold momentFactor
  exact mul_nonneg hm (by linarith)

private theorem exponent_nonneg (m : ℝ) (hm : 1 ≤ m) :
    0 ≤ momentExponent m := by
  unfold momentExponent
  linarith

private theorem denominator_pos (m : ℝ) (hm : 5 ≤ m) : 0 < m^2-4 := by
  have h := mul_pos (show 0 < m-2 by linarith) (show 0 < m+2 by linarith)
  nlinarith only [h]

private theorem le_of_square_comparison {s t : ℝ} (ht : 0 ≤ t) (h : s^2 ≤ t^2) :
    s ≤ t := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < s+t by linarith only [hn, ht])
  nlinarith only [hp, h]

private theorem midpoint_le_of_product {M U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hprod : M^2 = U*V) : M ≤ (U+V)/2 := by
  apply le_of_square_comparison (show 0 ≤ (U+V)/2 by linarith)
  nlinarith only [hprod, sq_nonneg (U-V)]

theorem evenFactor_sq (m : ℝ) (hm : 5 ≤ m) :
    evenFactor m ^ 2 = (m^2-1)/(m^2-4) := by
  have hd := denominator_pos m hm
  have hn : 0 ≤ m^2-1 := by linarith only [hd]
  unfold evenFactor
  exact Real.sq_sqrt (div_nonneg hn hd.le)

theorem evenFactor_nonneg (m : ℝ) : 0 ≤ evenFactor m := by
  unfold evenFactor
  exact Real.sqrt_nonneg _

theorem evenFactor_bounds (m : ℝ) (hm : 5 ≤ m) :
    1 ≤ evenFactor m ∧ evenFactor m ≤ 1+3/(2*(m^2-4)) := by
  have hd := denominator_pos m hm
  have hc := evenFactor_nonneg m
  have ht : 0 ≤ 3/(m^2-4) := div_nonneg (by norm_num) hd.le
  have heq : (m^2-1)/(m^2-4) = 1+3/(m^2-4) := by
    field_simp [ne_of_gt hd]
    ring
  have hsq : evenFactor m ^ 2 = 1+3/(m^2-4) := by
    rw [evenFactor_sq m hm, heq]
  have hhalf : 3/(2*(m^2-4)) = (3/(m^2-4))/2 := by
    field_simp [ne_of_gt hd]
  constructor
  · apply le_of_square_comparison hc
    nlinarith only [hsq, ht]
  · rw [hhalf]
    nlinarith only [hsq, sq_nonneg (evenFactor m-1)]

/-! ## Interpolation of differences of powers -/

private def momentDensity (m u : ℝ) : ℝ :=
  (momentFactor m * momentExponent m) * u^(momentExponent m-1)

private theorem density_coefficient_identity (m : ℝ) (hm : 6 ≤ m) :
    (momentFactor m * momentExponent m)^2 =
      evenFactor m ^ 2 *
        ((momentFactor (m-1)*momentExponent (m-1)) *
          (momentFactor (m+1)*momentExponent (m+1))) := by
  have hd := denominator_pos m (by linarith : 5 ≤ m)
  rw [evenFactor_sq m (by linarith)]
  unfold momentFactor momentExponent
  field_simp [ne_of_gt hd]
  ring

private theorem density_midpoint_power (m u : ℝ) (hm : 6 ≤ m) (hu : 0 ≤ u) :
    (u^(momentExponent m-1))^2 =
      u^(momentExponent (m-1)-1) * u^(momentExponent (m+1)-1) := by
  have hp : 0 ≤ momentExponent m-1 := by unfold momentExponent; linarith
  have hl : 0 ≤ momentExponent (m-1)-1 := by unfold momentExponent; linarith
  have hr : 0 ≤ momentExponent (m+1)-1 := by unfold momentExponent; linarith
  calc
    _ = u^(momentExponent m-1) * u^(momentExponent m-1) := by rw [pow_two]
    _ = u^((momentExponent m-1)+(momentExponent m-1)) :=
      (Real.rpow_add_of_nonneg hu hp hp).symm
    _ = u^((momentExponent (m-1)-1)+(momentExponent (m+1)-1)) := by
      rw [show (momentExponent m-1)+(momentExponent m-1) =
        (momentExponent (m-1)-1)+(momentExponent (m+1)-1) by
          unfold momentExponent; ring]
    _ = _ := Real.rpow_add_of_nonneg hu hl hr

private theorem momentDensity_nonneg (m u : ℝ) (hm : 5 ≤ m) (hu : 0 ≤ u) :
    0 ≤ momentDensity m u := by
  unfold momentDensity
  exact mul_nonneg
    (mul_nonneg (factor_nonneg m (by linarith)) (exponent_nonneg m (by linarith)))
    (Real.rpow_nonneg hu _)

private theorem momentDensity_continuous (m : ℝ) (hm : 5 ≤ m) :
    Continuous (momentDensity m) := by
  have hp : 0 ≤ momentExponent m-1 := by unfold momentExponent; linarith
  unfold momentDensity
  exact continuous_const.mul (Real.continuous_rpow_const hp)

private theorem density_mix (m u : ℝ) (hm : 6 ≤ m) (hu : 0 ≤ u) :
    momentDensity m u ≤ evenFactor m/2 *
      (momentDensity (m-1) u + momentDensity (m+1) u) := by
  let C := evenFactor m
  let L := momentDensity (m-1) u
  let R := momentDensity (m+1) u
  let M := momentDensity m u
  have hC : 0 ≤ C := evenFactor_nonneg m
  have hL : 0 ≤ L := momentDensity_nonneg (m-1) u (by linarith) hu
  have hR : 0 ≤ R := momentDensity_nonneg (m+1) u (by linarith) hu
  have hprod : M^2 = (C*L)*(C*R) := by
    dsimp [M, L, R, C, momentDensity]
    rw [mul_pow, density_coefficient_identity m hm, density_midpoint_power m u hm hu]
    ring
  have hA : 0 ≤ C*L := mul_nonneg hC hL
  have hB : 0 ≤ C*R := mul_nonneg hC hR
  have h := midpoint_le_of_product hA hB hprod
  change M ≤ C/2*(L+R)
  calc
    _ ≤ (C*L+C*R)/2 := h
    _ = _ := by ring

/-- Integration preserves a pointwise comparison with a weighted sum. -/
private theorem integral_le_mix (a b c : ℝ) (f g h : ℝ → ℝ)
    (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hpoint : ∀ t ∈ Set.Icc a b, f t ≤ c*(g t+h t)) :
    (∫ t in a..b, f t) ≤ c*((∫ t in a..b, g t)+(∫ t in a..b, h t)) := by
  have hc : Continuous (fun t : ℝ => c*(g t+h t)) := continuous_const.mul (hg.add hh)
  calc
    _ ≤ (∫ t in a..b, c*(g t+h t)) :=
      intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b)
        (hc.intervalIntegrable a b) hpoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hg.intervalIntegrable a b) (hh.intervalIntegrable a b)]

private theorem integral_momentDensity (m a b : ℝ) (hm : 1 < m) :
    (∫ t in a..b, momentDensity m t) =
      momentFactor m * (b^(momentExponent m)-a^(momentExponent m)) := by
  have hp : 0 < momentExponent m := by unfold momentExponent; linarith
  have hi : (∫ t in a..b, t^(momentExponent m-1)) =
      (b^(momentExponent m)-a^(momentExponent m))/momentExponent m := by
    have h := integral_rpow (a := a) (b := b) (r := momentExponent m-1)
      (Or.inl (by linarith : -1 < momentExponent m-1))
    rw [show momentExponent m-1+1 = momentExponent m by ring] at h
    exact h
  unfold momentDensity
  rw [intervalIntegral.integral_const_mul, hi]
  field_simp [ne_of_gt hp]

/-- Weighted AM-GM on the densities gives the required excess interpolation. -/
theorem power_difference_mix (m v u : ℝ) (hm : 6 ≤ m) (hv : 0 ≤ v) (hvu : v ≤ u) :
    momentFactor m*(u^(momentExponent m)-v^(momentExponent m)) ≤
      evenFactor m/2 *
        (momentFactor (m-1)*(u^(momentExponent (m-1))-v^(momentExponent (m-1))) +
          momentFactor (m+1)*(u^(momentExponent (m+1))-v^(momentExponent (m+1)))) := by
  have h := integral_le_mix v u (evenFactor m/2)
    (momentDensity m) (momentDensity (m-1)) (momentDensity (m+1)) hvu
    (momentDensity_continuous m (by linarith))
    (momentDensity_continuous (m-1) (by linarith))
    (momentDensity_continuous (m+1) (by linarith))
    (fun t ht => density_mix m t hm (le_trans hv ht.1))
  rw [integral_momentDensity m v u (by linarith),
      integral_momentDensity (m-1) v u (by linarith),
      integral_momentDensity (m+1) v u (by linarith)] at h
  exact h

/-! ## Normalized moments and their baseline -/

def normalizedLeftMoment (m r : ℝ) : ℝ :=
  r^2*momentFactor m *
    (∫ y in (0 : ℝ)..1, (1-y)*(momentQuad r y)^(momentExponent m))

private def excessDensity (m r y : ℝ) : ℝ :=
  (r^2*(1-y)) * (momentFactor m *
    ((momentQuad r y)^(momentExponent m)-(y^2)^(momentExponent m)))

/-- This is r² m(m+1) times the excess moment of the manuscript. -/
def normalizedExcess (m r : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, excessDensity m r y

private theorem unit_rpow_integral (s : ℝ) (hs : 0 ≤ s) :
    (∫ y in (0 : ℝ)..1, y^s) = 1/(s+1) := by
  have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := s)
    (Or.inl (by linarith : -1 < s))
  have hs1 : s+1 ≠ 0 := ne_of_gt (by linarith)
  simpa [Real.zero_rpow hs1] using h

private theorem unit_weighted_rpow_integral (s : ℝ) (hs : 0 ≤ s) :
    (∫ y in (0 : ℝ)..1, (1-y)*y^s) = 1/((s+1)*(s+2)) := by
  have hf : Continuous (fun y : ℝ => y^s) := Real.continuous_rpow_const hs
  have hg : Continuous (fun y : ℝ => y^(s+1)) :=
    Real.continuous_rpow_const (by linarith : 0 ≤ s+1)
  calc
    _ = (∫ y in (0 : ℝ)..1, (y^s-y^(s+1))) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy0 : 0 ≤ y := by
        rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
        exact hy.1
      change (1-y)*y^s = y^s-y^(s+1)
      rw [Real.rpow_add_of_nonneg hy0 hs (show (0 : ℝ) ≤ 1 by norm_num), Real.rpow_one]
      ring
    _ = (∫ y in (0 : ℝ)..1, y^s) - (∫ y in (0 : ℝ)..1, y^(s+1)) :=
      intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
    _ = _ := by
      rw [unit_rpow_integral s hs, unit_rpow_integral (s+1) (by linarith)]
      have h1 : s+1 ≠ 0 := ne_of_gt (by linarith)
      have h2 : s+2 ≠ 0 := ne_of_gt (by linarith)
      have h2' : s+1+1 ≠ 0 := ne_of_gt (by linarith)
      field_simp [h1, h2, h2']
      ring

private theorem unit_baseline_integral (m : ℝ) (hm : 5 ≤ m) :
    (∫ y in (0 : ℝ)..1, (1-y)*(y^2)^(momentExponent m)) = 1/momentFactor m := by
  calc
    _ = (∫ y in (0 : ℝ)..1, (1-y)*y^(m-1)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
      have hpow : (y^2)^(momentExponent m) = y^(m-1) := by
        calc
          _ = (y^(2 : ℝ))^(momentExponent m) := by rw [Real.rpow_two]
          _ = y^((2 : ℝ)*momentExponent m) := (Real.rpow_mul hy.1 _ _).symm
          _ = _ := by rw [show (2 : ℝ)*momentExponent m = m-1 by
            unfold momentExponent; ring]
      change (1-y)*(y^2)^(momentExponent m) = (1-y)*y^(m-1)
      rw [hpow]
    _ = _ := by
      rw [unit_weighted_rpow_integral (m-1) (by linarith)]
      unfold momentFactor
      rw [show m-1+1=m by ring, show m-1+2=m+1 by ring]

private theorem quad_pow_continuous (m r : ℝ) (hm : 5 ≤ m) :
    Continuous (fun y : ℝ => (momentQuad r y)^(momentExponent m)) := by
  have hq : Continuous (momentQuad r) := by unfold momentQuad; fun_prop
  exact (Real.continuous_rpow_const (exponent_nonneg m (by linarith))).comp hq

private theorem baseline_pow_continuous (m : ℝ) (hm : 5 ≤ m) :
    Continuous (fun y : ℝ => (y^2)^(momentExponent m)) := by
  have hq : Continuous (fun y : ℝ => y^2) := by fun_prop
  exact (Real.continuous_rpow_const (exponent_nonneg m (by linarith))).comp hq

private theorem excessDensity_continuous (m r : ℝ) (hm : 5 ≤ m) :
    Continuous (excessDensity m r) := by
  have hweight : Continuous (fun y : ℝ => r^2*(1-y)) := by fun_prop
  unfold excessDensity
  exact hweight.mul (continuous_const.mul
    ((quad_pow_continuous m r hm).sub (baseline_pow_continuous m hm)))

theorem normalizedLeftMoment_eq (m r : ℝ) (hm : 5 ≤ m) :
    normalizedLeftMoment m r = r^2 + normalizedExcess m r := by
  let f : ℝ → ℝ := fun y => (1-y)*(momentQuad r y)^(momentExponent m)
  let g : ℝ → ℝ := fun y => (1-y)*(y^2)^(momentExponent m)
  have hw : Continuous (fun y : ℝ => 1-y) := by fun_prop
  have hf : Continuous f := hw.mul (quad_pow_continuous m r hm)
  have hg : Continuous g := hw.mul (baseline_pow_continuous m hm)
  have hh : (fun y : ℝ => excessDensity m r y) =
      fun y => (r^2*momentFactor m)*(f y-g y) := by
    funext y
    dsimp [excessDensity, f, g]
    ring
  have hbase : (∫ y in (0 : ℝ)..1, g y) = 1/momentFactor m :=
    unit_baseline_integral m hm
  have hfn : momentFactor m ≠ 0 := by
    unfold momentFactor
    exact mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  unfold normalizedExcess normalizedLeftMoment
  rw [hh, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1), hbase]
  change r^2*momentFactor m*(∫ y in (0 : ℝ)..1, f y) = _
  field_simp [hfn]
  ring

private theorem quad_ge_sq (r y : ℝ) (hr : r ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y^2 ≤ momentQuad r y := by
  have hysq : y^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy1) (show 0 ≤ 1+y by linarith)]
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hysq)
  unfold momentQuad
  nlinarith only [h]

theorem normalizedExcess_mix (m r : ℝ) (hm : 6 ≤ m) (hr : r ≤ 1) :
    normalizedExcess m r ≤ evenFactor m/2 *
      (normalizedExcess (m-1) r + normalizedExcess (m+1) r) := by
  unfold normalizedExcess
  apply integral_le_mix (0 : ℝ) 1 (evenFactor m/2)
    (excessDensity m r) (excessDensity (m-1) r) (excessDensity (m+1) r)
    (by norm_num) (excessDensity_continuous m r (by linarith))
    (excessDensity_continuous (m-1) r (by linarith))
    (excessDensity_continuous (m+1) r (by linarith))
  intro y hy
  have hyq := quad_ge_sq r y hr hy.1 hy.2
  have hw : 0 ≤ r^2*(1-y) := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hy.2)
  have h := power_difference_mix m (y^2) (momentQuad r y) hm (sq_nonneg y) hyq
  have hmul := mul_le_mul_of_nonneg_left h hw
  unfold excessDensity
  calc
    _ ≤ (r^2*(1-y)) * (evenFactor m/2 *
      (momentFactor (m-1)*((momentQuad r y)^(momentExponent (m-1))-(y^2)^(momentExponent (m-1))) +
        momentFactor (m+1)*((momentQuad r y)^(momentExponent (m+1))-(y^2)^(momentExponent (m+1))))) := hmul
    _ = _ := by ring

/-! ## The odd input and the even bound -/

theorem odd_normalizedLeftMoment_eq (k : ℕ) (r : ℝ) :
    normalizedLeftMoment (2*(k : ℝ)+1) r = oddNormalizedMoment k r := by
  unfold normalizedLeftMoment oddNormalizedMoment
  rw [show momentExponent (2*(k : ℝ)+1) = (k : ℝ) by unfold momentExponent; ring]
  simp only [Real.rpow_natCast, momentQuad, momentFactor]
  ring

theorem odd_normalizedExcess_le (k : ℕ) (r : ℝ) (hk : 2 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    normalizedExcess (2*(k : ℝ)+1) r ≤ 4*(1-r)-(1-r)^2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := normalizedLeftMoment_eq (2*(k : ℝ)+1) r (by linarith)
  rw [odd_normalizedLeftMoment_eq] at h
  nlinarith only [h, oddNormalizedMoment_le k r hk hr0 hr1]

/-- The even case with the exact interpolation factor. Here m = 2k. -/
theorem even_normalizedLeftMoment_le (k : ℕ) (r : ℝ) (hk : 3 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    normalizedLeftMoment (2*(k : ℝ)) r ≤
      r^2 + evenFactor (2*(k : ℝ))*(4*(1-r)-(1-r)^2) := by
  let m : ℝ := 2*(k : ℝ)
  let S : ℝ := 4*(1-r)-(1-r)^2
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : 6 ≤ m := by dsimp [m]; linarith
  have hL : normalizedExcess (m-1) r ≤ S := by
    have hk1 : 2 ≤ k-1 := by omega
    have hcast : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hindex : m-1 = 2*((k-1 : ℕ) : ℝ)+1 := by
      rw [hcast]
      dsimp [m]
      ring
    rw [hindex]
    exact odd_normalizedExcess_le (k-1) r hk1 hr0 hr1
  have hR : normalizedExcess (m+1) r ≤ S :=
    odd_normalizedExcess_le k r (by omega) hr0 hr1
  have hC : 0 ≤ evenFactor m/2 := div_nonneg (evenFactor_nonneg m) (by norm_num)
  have hsum : normalizedExcess (m-1) r + normalizedExcess (m+1) r ≤ S+S :=
    add_le_add hL hR
  have hmul := mul_le_mul_of_nonneg_left hsum hC
  change normalizedLeftMoment m r ≤ r^2+evenFactor m*S
  rw [normalizedLeftMoment_eq m r (by linarith)]
  calc
    _ ≤ r^2+evenFactor m/2*(normalizedExcess (m-1) r+normalizedExcess (m+1) r) :=
      add_le_add_right (normalizedExcess_mix m r hm hr1) _
    _ ≤ r^2+evenFactor m/2*(S+S) := add_le_add_right hmul _
    _ = _ := by ring

theorem even_normalized_sub_le (k : ℕ) (r : ℝ) (hk : 3 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    normalizedLeftMoment (2*(k : ℝ)) r-r ≤
      (3+6/((2*(k : ℝ))^2-4))*(1-r) := by
  let m : ℝ := 2*(k : ℝ)
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : 6 ≤ m := by dsimp [m]; linarith
  have hC := evenFactor_bounds m (by linarith)
  have hd := denominator_pos m (by linarith)
  have hCδ : 0 ≤ (evenFactor m-1)*(1-r)^2 :=
    mul_nonneg (sub_nonneg.mpr hC.1) (sq_nonneg _)
  have hbase : normalizedLeftMoment m r ≤
      r^2+evenFactor m*(4*(1-r)-(1-r)^2) :=
    even_normalizedLeftMoment_le k r hk hr0 hr1
  have hleft : normalizedLeftMoment m r-r ≤ (4*evenFactor m-1)*(1-r) := by
    nlinarith only [hbase, hCδ]
  have heq : 4*(3/(2*(m^2-4))) = 6/(m^2-4) := by
    field_simp [ne_of_gt hd]
    ring
  have hcoeff : 4*evenFactor m-1 ≤ 3+6/(m^2-4) := by
    linarith only [hC.2, heq]
  exact le_trans hleft (mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hr1))

/-! ## Return to the original real variable and combine the two parities -/

def leftMoment (m x : ℝ) : ℝ :=
  momentFactor m * (∫ v in (0 : ℝ)..x, v*((1-x^2)+(x-v)^2)^(momentExponent m))

theorem leftMoment_eq_normalized (m x : ℝ) :
    x^2*leftMoment m x = normalizedLeftMoment m (x^2) := by
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hsub : (∫ v in (0 : ℝ)..x, f v) = x*(∫ y in (0 : ℝ)..1, f (x-x*y)) := by
    simpa only [smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero] using
      (intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1) f x x).symm
  have hf : (fun y : ℝ => f (x-x*y)) =
      fun y : ℝ => x*((1-y)*(momentQuad (x^2) y)^(momentExponent m)) := by
    funext y
    dsimp [f, momentQuad]
    rw [show x-(x-x*y)=x*y by ring, mul_pow, show x-x*y=x*(1-y) by ring]
    ring
  rw [hf, intervalIntegral.integral_const_mul] at hsub
  unfold leftMoment normalizedLeftMoment
  change x^2*(momentFactor m*(∫ v in (0 : ℝ)..x, f v)) = _
  rw [hsub]
  ring

def leftError (m : ℕ) : ℝ :=
  if m % 2 = 0 then 6/((m : ℝ)^2-4) else 0

/-- The uniform bound r(L_m-1) ≤ (3+ε_m)(1-r), for every m ≥ 5. -/
theorem uniform_leftMoment_le (m : ℕ) (x : ℝ) (hm : 5 ≤ m)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x^2*(leftMoment (m : ℝ) x-1) ≤ (3+leftError m)*(1-x^2) := by
  have hr0 : 0 ≤ x^2 := sq_nonneg x
  have hr1 : x^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]
  rw [mul_sub, leftMoment_eq_normalized, mul_one]
  let k := m/2
  by_cases he : m % 2 = 0
  · have hkm : m = 2*k := by dsimp [k]; omega
    have hk : 3 ≤ k := by omega
    have hcast : (m : ℝ) = 2*(k : ℝ) := by exact_mod_cast hkm
    have hE : leftError m = 6/((m : ℝ)^2-4) := by simp [leftError, he]
    rw [hE, hcast]
    exact even_normalized_sub_le k (x^2) hk hr0 hr1
  · have hkm : m = 2*k+1 := by dsimp [k]; omega
    have hk : 2 ≤ k := by omega
    have hcast : (m : ℝ) = 2*(k : ℝ)+1 := by exact_mod_cast hkm
    have hE : leftError m = 0 := by simp [leftError, he]
    rw [hE, hcast, add_zero, odd_normalizedLeftMoment_eq]
    linarith only [oddNormalizedMoment_le k (x^2) hk hr0 hr1]

theorem leftError_nonneg (m : ℕ) (hm : 5 ≤ m) : 0 ≤ leftError m := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold leftError
  split
  · exact div_nonneg (by norm_num) (denominator_pos (m : ℝ) hmR).le
  · exact le_rfl

/-- The manuscript's `D(L_m-1) ≤ (3+ε_m) B` using its geometric bounds. -/
theorem uniform_left_geometry (m : ℕ) (x D B : ℝ) (hm : 5 ≤ m)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hD0 : 0 ≤ D) (hD : D ≤ x^2)
    (hB : 1-x^2 ≤ B) :
    D*(leftMoment (m : ℝ) x-1) ≤ (3+leftError m)*B := by
  have hr1 : x^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]
  have hB0 : 0 ≤ B := le_trans (sub_nonneg.mpr hr1) hB
  have hc : 0 ≤ 3+leftError m := by linarith only [leftError_nonneg m hm]
  by_cases hL : 0 ≤ leftMoment (m : ℝ) x-1
  · calc
      _ ≤ x^2*(leftMoment (m : ℝ) x-1) := mul_le_mul_of_nonneg_right hD hL
      _ ≤ (3+leftError m)*(1-x^2) := uniform_leftMoment_le m x hm hx0 hx1
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hc
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hD0 (le_of_lt (lt_of_not_ge hL)))
      (mul_nonneg hc hB0)

/-! ## The origin integral: control both sides of the quadratic's minimum. -/

def polarA (a : ℝ) : ℝ := 1-a^2

def originBeta (a x t : ℝ) : ℝ := 1-2*a*x*t+a^2*t^2

def originB (a x : ℝ) : ℝ := 1-2*a*x+a^2

def originD (a x : ℝ) : ℝ := 1-originB a x

def originMoment (m a x : ℝ) : ℝ :=
  a^2*momentFactor m *
    (∫ t in (0 : ℝ)..1, t*(originBeta a x t)^(momentExponent m))

def tailMoment (m r z : ℝ) : ℝ :=
  r*momentFactor m *
    (∫ w in (0 : ℝ)..z, (1+w)*(momentQuad r w)^(momentExponent m))

private theorem sq_le_one_of_mem (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x^2 ≤ 1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by linarith)]

private theorem quad_nonneg (r w : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ momentQuad r w := by
  unfold momentQuad
  exact add_nonneg (sub_nonneg.mpr hr1) (mul_nonneg hr0 (sq_nonneg w))

private theorem quad_pow_cont (r p : ℝ) (hp : 0 ≤ p) :
    Continuous (fun w : ℝ => (momentQuad r w)^p) := by
  have hq : Continuous (momentQuad r) := by unfold momentQuad; fun_prop
  exact (Real.continuous_rpow_const hp).comp hq

private theorem tail_integrand_cont (m r : ℝ) (hm : 5 ≤ m) :
    Continuous (fun w : ℝ => (1+w)*(momentQuad r w)^(momentExponent m)) := by
  have hc : Continuous (fun w : ℝ => 1+w) := by fun_prop
  exact hc.mul (quad_pow_cont r (momentExponent m) (exponent_nonneg m (by linarith)))

private theorem shifted_integrand_cont (m x : ℝ) (hm : 5 ≤ m) :
    Continuous (fun v : ℝ => v*((1-x^2)+(x-v)^2)^(momentExponent m)) := by
  have hq : Continuous (fun v : ℝ => (1-x^2)+(x-v)^2) := by fun_prop
  exact continuous_id.mul ((Real.continuous_rpow_const
    (exponent_nonneg m (by linarith))).comp hq)

/-! ## The change of variable and splitting at the minimum -/

theorem originMoment_eq_shift_integral (m a x : ℝ) :
    originMoment m a x = momentFactor m *
      (∫ v in (0 : ℝ)..a, v*((1-x^2)+(x-v)^2)^(momentExponent m)) := by
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hsub : (∫ v in (0 : ℝ)..a, f v) =
      a*(∫ t in (0 : ℝ)..1, f (a*t)) := by
    simpa only [smul_eq_mul, mul_one, mul_zero] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f a).symm
  have hf : (fun t : ℝ => f (a*t)) =
      fun t : ℝ => a*(t*(originBeta a x t)^(momentExponent m)) := by
    funext t
    dsimp [f, originBeta]
    rw [show (1-x^2)+(x-a*t)^2 = 1-2*a*x*t+a^2*t^2 by ring]
    ring
  rw [hf, intervalIntegral.integral_const_mul] at hsub
  unfold originMoment
  change a^2*momentFactor m*(∫ t in (0 : ℝ)..1, t*(originBeta a x t)^(momentExponent m)) =
    momentFactor m*(∫ v in (0 : ℝ)..a, f v)
  rw [hsub]
  ring

theorem originMoment_le_left (m a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 ≤ a) (hax : a ≤ x) (hx1 : x ≤ 1) :
    originMoment m a x ≤ leftMoment m x := by
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hx0 : 0 ≤ x := le_trans ha0 hax
  have hdelta : 0 ≤ 1-x^2 := sub_nonneg.mpr (sq_le_one_of_mem x hx0 hx1)
  have hf : Continuous f := shifted_integrand_cont m x hm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a x)
  have hn : 0 ≤ (∫ v in a..x, f v) := by
    apply intervalIntegral.integral_nonneg hax
    intro v hv
    dsimp [f]
    exact mul_nonneg (le_trans ha0 hv.1)
      (Real.rpow_nonneg (add_nonneg hdelta (sq_nonneg _)) _)
  have hi : (∫ v in (0 : ℝ)..a, f v) ≤ ∫ v in (0 : ℝ)..x, f v := by
    linarith only [hadd, hn]
  rw [originMoment_eq_shift_integral]
  unfold leftMoment
  exact mul_le_mul_of_nonneg_left hi (factor_nonneg m (by linarith))

theorem originMoment_sub_left_eq_tail (m a x : ℝ) (hm : 5 ≤ m) (hx : x ≠ 0) :
    originMoment m a x-leftMoment m x = tailMoment m (x^2) ((a-x)/x) := by
  let z : ℝ := (a-x)/x
  let f : ℝ → ℝ := fun v => v*((1-x^2)+(x-v)^2)^(momentExponent m)
  have hf : Continuous f := shifted_integrand_cont m x hm
  have htop : x+x*z = a := by
    dsimp [z]
    field_simp [hx]
    ring
  have hsub : (∫ v in x..a, f v) = x*(∫ w in (0 : ℝ)..z, f (x+x*w)) := by
    simpa only [smul_eq_mul, htop, mul_zero, add_zero] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := z) f x x).symm
  have hfun : (fun w : ℝ => f (x+x*w)) =
      fun w : ℝ => x*((1+w)*(momentQuad (x^2) w)^(momentExponent m)) := by
    funext w
    dsimp [f, momentQuad]
    rw [show (1-x^2)+(x-(x+x*w))^2 = (1-x^2)+x^2*w^2 by ring]
    ring
  rw [hfun, intervalIntegral.integral_const_mul] at hsub
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x a)
  calc
    _ = momentFactor m*(∫ v in x..a, f v) := by
      rw [originMoment_eq_shift_integral]
      unfold leftMoment
      change momentFactor m*(∫ v in (0 : ℝ)..a, f v)-
        momentFactor m*(∫ v in (0 : ℝ)..x, f v) = _
      rw [← hadd]
      ring
    _ = _ := by
      unfold tailMoment
      change momentFactor m*(∫ v in x..a, f v) = x^2*momentFactor m*
        (∫ w in (0 : ℝ)..z, (1+w)*(momentQuad (x^2) w)^(momentExponent m))
      rw [hsub]
      ring

/-! ## The two endpoint bounds for the tail integral -/

private theorem integral_one_add (z : ℝ) :
    (∫ w in (0 : ℝ)..z, (1 : ℝ)+w) = z+z^2/2 := by
  have hf : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 z :=
    continuous_const.intervalIntegrable 0 z
  have hg : IntervalIntegrable (fun w : ℝ => w) volume 0 z :=
    continuous_id.intervalIntegrable 0 z
  have hpow : (∫ w in (0 : ℝ)..z, w) = z^2/2 := by
    simp
  rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_const, hpow]
  simp [smul_eq_mul]

theorem tailMoment_endpoint_one (m r z : ℝ) (hm : 5 ≤ m)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) :
    tailMoment m r z ≤ r*momentFactor m*(momentQuad r z)^(momentExponent m)*(z+z^2/2) := by
  let p := momentExponent m
  let f : ℝ → ℝ := fun w => (1+w)*(momentQuad r w)^p
  let g : ℝ → ℝ := fun w => (momentQuad r z)^p*(1+w)
  have hp : 0 ≤ p := exponent_nonneg m (by linarith)
  have hf : Continuous f := tail_integrand_cont m r hm
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcomp : ∀ w ∈ Set.Icc (0 : ℝ) z, f w ≤ g w := by
    intro w hw
    have hsq : w^2 ≤ z^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ z+w by linarith [hw.1])]
    have hq : momentQuad r w ≤ momentQuad r z := by
      unfold momentQuad
      exact add_le_add_right (mul_le_mul_of_nonneg_left hsq hr0) _
    have hpow := Real.rpow_le_rpow (quad_nonneg r w hr0 hr1) hq hp
    calc
      f w ≤ (1+w)*(momentQuad r z)^p := mul_le_mul_of_nonneg_left hpow (by linarith [hw.1])
      _ = g w := by dsimp [g]; ring
  have hi := intervalIntegral.integral_mono_on (μ := volume) hz0 (hf.intervalIntegrable 0 z)
    (hg.intervalIntegrable 0 z) hcomp
  change (∫ w in (0 : ℝ)..z, f w) ≤
    (∫ w in (0 : ℝ)..z, (momentQuad r z)^p*(1+w)) at hi
  rw [intervalIntegral.integral_const_mul, integral_one_add] at hi
  unfold tailMoment
  change r*momentFactor m*(∫ w in (0 : ℝ)..z, f w) ≤ _
  have hcoef : 0 ≤ r*momentFactor m := mul_nonneg hr0 (factor_nonneg m (by linarith))
  calc
    _ ≤ r*momentFactor m*((momentQuad r z)^p*(z+z^2/2)) :=
      mul_le_mul_of_nonneg_left hi hcoef
    _ = _ := by dsimp [p]; ring

private theorem affine_rpow_scaled (d r z p : ℝ) (hp : 0 ≤ p) :
    r*z*(p+1)*(∫ w in (0 : ℝ)..z, (d+r*z*w)^p) =
      (d+r*z^2)^(p+1)-d^(p+1) := by
  have hsub : r*z*(∫ w in (0 : ℝ)..z, (d+r*z*w)^p) =
      ∫ u in d..d+r*z^2, u^p := by
    simpa [smul_eq_mul, pow_two, mul_assoc] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := z)
        (fun u : ℝ => u^p) (r*z) d)
  have hi := integral_rpow (a := d) (b := d+r*z^2) (r := p)
    (Or.inl (by linarith : -1 < p))
  have hp1 : p+1 ≠ 0 := ne_of_gt (by linarith)
  calc
    _ = (p+1)*(r*z*(∫ w in (0 : ℝ)..z, (d+r*z*w)^p)) := by ring
    _ = (p+1)*(∫ u in d..d+r*z^2, u^p) := by rw [hsub]
    _ = _ := by rw [hi]; field_simp [hp1]

private theorem quadratic_rpow_scaled (d r z p : ℝ) (hp : 0 ≤ p) :
    2*r*(p+1)*(∫ w in (0 : ℝ)..z, w*(d+r*w^2)^p) =
      (d+r*z^2)^(p+1)-d^(p+1) := by
  let F : ℝ → ℝ := fun w => (d+r*w^2)^(p+1)
  have hd (w : ℝ) : HasDerivAt F (2*r*(p+1)*(w*(d+r*w^2)^p)) w := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 w := hasDerivAt_id w
    have hq : HasDerivAt (fun t : ℝ => d+r*t^2) (2*r*w) w := by
      convert! ((hid.fun_pow 2).const_mul r).const_add d using 1
      ring
    have h := hq.rpow_const (p := p+1) (Or.inr (by linarith : 1 ≤ p+1))
    rw [show p+1-1=p by ring] at h
    unfold F
    convert! h using 1
    ring
  have hq : Continuous (fun w : ℝ => d+r*w^2) := by fun_prop
  have hpow : Continuous (fun w : ℝ => (d+r*w^2)^p) := (Real.continuous_rpow_const hp).comp hq
  have hc : Continuous (fun w : ℝ => 2*r*(p+1)*(w*(d+r*w^2)^p)) :=
    continuous_const.mul (continuous_id.mul hpow)
  have hi : (∫ w in (0 : ℝ)..z, 2*r*(p+1)*(w*(d+r*w^2)^p)) = F z-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hd w)
      (hc.intervalIntegrable 0 z)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa [F] using hi

theorem tailMoment_endpoint_two (m r z : ℝ) (hm : 5 ≤ m)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 < z) :
    tailMoment m r z ≤ m*(1+2/z)*
      ((momentQuad r z)^(momentExponent m+1)-(1-r)^(momentExponent m+1)) := by
  let p := momentExponent m
  let f : ℝ → ℝ := fun w => (1+w)*(momentQuad r w)^p
  let g : ℝ → ℝ := fun w => ((1-r)+r*z*w)^p
  let h : ℝ → ℝ := fun w => w*(momentQuad r w)^p
  let C : ℝ := (momentQuad r z)^(p+1)-(1-r)^(p+1)
  have hp : 0 ≤ p := exponent_nonneg m (by linarith)
  have hf : Continuous f := tail_integrand_cont m r hm
  have hg : Continuous g := by
    have hq : Continuous (fun w : ℝ => (1-r)+r*z*w) := by fun_prop
    exact (Real.continuous_rpow_const hp).comp hq
  have hh : Continuous h := continuous_id.mul (quad_pow_cont r p hp)
  have hgh : Continuous (fun w : ℝ => g w+h w) := hg.add hh
  have hcomp : ∀ w ∈ Set.Icc (0 : ℝ) z, f w ≤ g w+h w := by
    intro w hw
    have hsq : w^2 ≤ z*w := by
      nlinarith only [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
    have hq : momentQuad r w ≤ (1-r)+r*z*w := by
      have hh' := mul_le_mul_of_nonneg_left hsq hr0
      unfold momentQuad
      nlinarith only [hh']
    have hpow := Real.rpow_le_rpow (quad_nonneg r w hr0 hr1) hq hp
    calc
      f w = (momentQuad r w)^p+h w := by dsimp [f, h]; ring
      _ ≤ g w+h w := add_le_add_left hpow _
  have hi := intervalIntegral.integral_mono_on (μ := volume) hz0.le (hf.intervalIntegrable 0 z)
    (hgh.intervalIntegrable 0 z) hcomp
  rw [intervalIntegral.integral_add (hg.intervalIntegrable 0 z) (hh.intervalIntegrable 0 z)] at hi
  have hA : r*z*(p+1)*(∫ w in (0 : ℝ)..z, g w) = C := by
    simpa [g, C, momentQuad] using affine_rpow_scaled (1-r) r z p hp
  have hB : 2*r*(p+1)*(∫ w in (0 : ℝ)..z, h w) = C := by
    simpa [h, C, momentQuad] using quadratic_rpow_scaled (1-r) r z p hp
  have hA' : r*momentFactor m*(∫ w in (0 : ℝ)..z, g w) = (2*m/z)*C := by
    rw [← hA]
    unfold momentFactor
    dsimp [p, momentExponent]
    field_simp [ne_of_gt hz0]
    ring
  have hB' : r*momentFactor m*(∫ w in (0 : ℝ)..z, h w) = m*C := by
    rw [← hB]
    unfold momentFactor
    dsimp [p, momentExponent]
    ring
  have hcoef : 0 ≤ r*momentFactor m := mul_nonneg hr0 (factor_nonneg m (by linarith))
  unfold tailMoment
  change r*momentFactor m*(∫ w in (0 : ℝ)..z, f w) ≤ m*(1+2/z)*C
  calc
    _ ≤ r*momentFactor m*((∫ w in (0 : ℝ)..z, g w)+(∫ w in (0 : ℝ)..z, h w)) :=
      mul_le_mul_of_nonneg_left hi hcoef
    _ = r*momentFactor m*(∫ w in (0 : ℝ)..z, g w)+
        r*momentFactor m*(∫ w in (0 : ℝ)..z, h w) := by ring
    _ = _ := by rw [hA', hB']; ring

/-! ## The uniform exponential decay -/

theorem origin_log_bound (B : ℝ) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    2*(1-B)/(1+B) ≤ -Real.log B := by
  have ht : 0 ≤ (1-B)/B := div_nonneg (sub_nonneg.mpr hB1) hB0.le
  have h := Real.le_log_one_add_of_nonneg ht
  have h1 : 1+(1-B)/B = B⁻¹ := by field_simp [ne_of_gt hB0]; ring
  have hden : (1-B)/B+2 ≠ 0 := ne_of_gt (by linarith)
  have hden' : 1+B ≠ 0 := ne_of_gt (by linarith)
  have h2 : 2*((1-B)/B)/((1-B)/B+2) = 2*(1-B)/(1+B) := by
    apply (div_eq_div_iff hden hden').2
    field_simp [ne_of_gt hB0]
    ring
  rw [h1, Real.log_inv, h2] at h
  exact h

private theorem exp_three_gt_twenty : (20 : ℝ) < Real.exp 3 := by
  have h := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem exp_tau_lower (τ : ℝ) (hτ : 6 ≤ τ) :
    20*(τ/6)^2 ≤ Real.exp (τ/2) := by
  let y : ℝ := (τ-6)/4
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hlin : τ/6 ≤ y+1 := by dsimp [y]; linarith
  have hpow : (τ/6)^2 ≤ (Real.exp y)^2 := by
    have h := le_trans hlin (Real.add_one_le_exp y)
    simpa only [pow_two] using mul_le_mul h h (by linarith : 0 ≤ τ/6) (Real.exp_nonneg y)
  have heq : Real.exp (τ/2) = Real.exp 3*(Real.exp y)^2 := by
    rw [show τ/2=3+(y+y) by dsimp [y]; ring, Real.exp_add, Real.exp_add, pow_two]
  calc
    _ ≤ 20*(Real.exp y)^2 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ Real.exp 3*(Real.exp y)^2 :=
      mul_le_mul_of_nonneg_right exp_three_gt_twenty.le (sq_nonneg _)
    _ = _ := heq.symm

private theorem rpow_previous (B p : ℝ) (hB : 0 < B) : B^p = B^(p-1)*B := by
  calc
    _ = B^((p-1)+1) := by rw [show p-1+1=p by ring]
    _ = _ := by rw [Real.rpow_add hB, Real.rpow_one]

theorem origin_decay_bounds (m B D : ℝ) (hm : 6 ≤ m) (hB0 : 0 < B) (hD0 : 0 < D)
    (hBD : B+D=1) (hτ : 6 ≤ m*D) :
    (m*D)^2*B^(momentExponent m-1) ≤ 9/5 ∧
      (m*D)*B^(momentExponent m) ≤ 3/10 := by
  have hB1 : B ≤ 1 := by linarith only [hBD, hD0]
  have hB_eq : 1-B = D := by linarith only [hBD]
  have hlog := origin_log_bound B hB0 hB1
  rw [hB_eq] at hlog
  have hden : 0 < 1+B := by linarith
  have hp : 0 ≤ momentExponent m-1 := by unfold momentExponent; linarith
  have hratio : m*D/2 ≤ (m-3)*D/(1+B) := by
    apply (le_div_iff₀ hden).2
    have h := mul_nonneg hD0.le (sub_nonneg.mpr hτ)
    rw [show B=1-D by linarith only [hBD]]
    nlinarith only [h]
  have hlogscale : m*D/2 ≤ (momentExponent m-1)*(-Real.log B) := by
    calc
      _ ≤ (m-3)*D/(1+B) := hratio
      _ = (momentExponent m-1)*(2*D/(1+B)) := by unfold momentExponent; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hp
  let s : ℝ := B^(momentExponent m-1)
  let τ : ℝ := m*D
  have hs : 0 ≤ s := Real.rpow_nonneg hB0.le _
  have hτ' : 6 ≤ τ := hτ
  have hEmul : Real.exp (τ/2)*s ≤ 1 := by
    calc
      _ = Real.exp (τ/2+Real.log B*(momentExponent m-1)) := by
        dsimp [s]
        rw [Real.rpow_def_of_pos hB0, Real.exp_add]
      _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        dsimp [τ]
        nlinarith only [hlogscale]
      _ = _ := Real.exp_zero
  have hfirst : τ^2*s ≤ 9/5 := by
    have h := mul_le_mul_of_nonneg_right (exp_tau_lower τ hτ') hs
    nlinarith only [h, hEmul]
  have hsplit : B^(momentExponent m) = s*B := rpow_previous B (momentExponent m) hB0
  have hsecond : τ*B^(momentExponent m) ≤ 3/10 := by
    rw [hsplit]
    have hτs : 0 ≤ τ*s := mul_nonneg (by linarith) hs
    have h₁ := mul_le_mul_of_nonneg_right hB1 hτs
    have h₂ := mul_le_mul_of_nonneg_right hτ' hτs
    nlinarith only [h₁, h₂, hfirst]
  exact ⟨hfirst, hsecond⟩

/-! ## Combining the two endpoint estimates -/

theorem tailMoment_scaled_le (m r z B D : ℝ) (hm : 6 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hB : B=momentQuad r z) (hD : D=r*(1-z^2)) (hB0 : 0 < B)
    (hτ : 6 ≤ m*D) : D*tailMoment m r z ≤ (3/2)*(1+1/m)*B := by
  have hm0 : 0 < m := by linarith
  have hD0 : 0 < D := by
    rw [hD]
    have h : 0 < 1-z^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by linarith)]
    exact mul_pos hr0 h
  have hBD : B+D=1 := by rw [hB, hD]; unfold momentQuad; ring
  have hs := origin_decay_bounds m B D hm hB0 hD0 hBD hτ
  let p := momentExponent m
  have hp : 0 ≤ p := exponent_nonneg m (by linarith)
  have hBp : 0 ≤ B^p := Real.rpow_nonneg hB0.le _
  have hmF := factor_nonneg m hm0.le
  have hInv : 0 ≤ 1/m := by positivity
  by_cases hz : z ≤ 1/2
  · have hzsq : z^2 ≤ 1/4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1/2+z by linarith)]
    have hsmall : z+z^2/2 ≤ (5/6)*(1-z^2) := by nlinarith only [hz, hzsq]
    have hT := tailMoment_endpoint_one m r z (by linarith) hr0.le hr1 hz0.le
    rw [← hB] at hT
    change tailMoment m r z ≤ r*momentFactor m*B^p*(z+z^2/2) at hT
    have hc : 0 ≤ r*momentFactor m*B^p := mul_nonneg (mul_nonneg hr0.le hmF) hBp
    have hT' := le_trans hT (mul_le_mul_of_nonneg_left hsmall hc)
    have hfac : momentFactor m*D^2 = (1+1/m)*(m*D)^2 := by
      unfold momentFactor
      field_simp [ne_of_gt hm0]
    have hcoef : 0 ≤ (5/6:ℝ)*(1+1/m)*B := by positivity
    calc
      _ ≤ D*(r*momentFactor m*B^p*((5/6)*(1-z^2))) :=
        mul_le_mul_of_nonneg_left hT' hD0.le
      _ = (5/6)*(momentFactor m*D^2)*B^p := by rw [hD]; ring
      _ = ((5/6)*(1+1/m)*B)*((m*D)^2*B^(p-1)) := by
        rw [hfac, rpow_previous B p hB0]
        ring
      _ ≤ ((5/6)*(1+1/m)*B)*(9/5) := mul_le_mul_of_nonneg_left hs.1 hcoef
      _ = _ := by ring
  · have hz' : (1/2 : ℝ) ≤ z := le_of_lt (lt_of_not_ge hz)
    have hzfactor : 1+2/z ≤ 5 := by
      have h : (2 : ℝ)/z ≤ 4 := (div_le_iff₀ hz0).2 (by linarith only [hz'])
      linarith only [h]
    have hT := tailMoment_endpoint_two m r z (by linarith) hr0.le hr1 hz0
    rw [← hB] at hT
    change tailMoment m r z ≤ m*(1+2/z)*(B^(p+1)-(1-r)^(p+1)) at hT
    have hcoef : 0 ≤ m*(1+2/z) := by positivity
    have hdelta : 0 ≤ (1-r)^(p+1) := Real.rpow_nonneg (sub_nonneg.mpr hr1) _
    have hP : 0 ≤ B^(p+1) := Real.rpow_nonneg hB0.le _
    have hT' : tailMoment m r z ≤ m*5*B^(p+1) := by
      calc
        _ ≤ m*(1+2/z)*B^(p+1) := le_trans hT
          (mul_le_mul_of_nonneg_left (sub_le_self _ hdelta) hcoef)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzfactor hm0.le) hP
    have hPsplit : B^(p+1) = B^p*B := by rw [Real.rpow_add hB0, Real.rpow_one]
    calc
      _ ≤ D*(m*5*B^(p+1)) := mul_le_mul_of_nonneg_left hT' hD0.le
      _ = (5*B)*((m*D)*B^p) := by rw [hPsplit]; ring
      _ ≤ (5*B)*(3/10) := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = (3/2)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hInv]) hB0.le

/-! ## Degree constants and the polar geometry -/

private theorem square_lower (M c : ℝ) (hc : 0 ≤ c) (hM : c ≤ M) : c^2 ≤ M^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M+c by linarith)]

private theorem left_coeff_le (m : ℕ) (hm : 5 ≤ m) : 3+leftError m ≤ (24/5 : ℝ) := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs := square_lower (m : ℝ) 5 (by norm_num) hmR
  have hd : 0 < (m : ℝ)^2-4 := by linarith only [hs]
  have hbound : (6 : ℝ)/((m : ℝ)^2-4) ≤ 1 := (div_le_iff₀ hd).2 (by linarith only [hs])
  by_cases he : m % 2=0
  · rw [show leftError m = 6/((m : ℝ)^2-4) by simp [leftError, he]]
    linarith only [hbound]
  · simp [leftError, he]
    norm_num

private theorem tail_coeff_le (m : ℕ) (hm : 7 ≤ m) :
    3+leftError m+(3/2)*(1+1/(m : ℝ)) ≤ (24/5 : ℝ) := by
  have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  by_cases he : m % 2=0
  · have hm8 : 8 ≤ m := by omega
    have hm8R : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    have hs := square_lower (m : ℝ) 8 (by norm_num) hm8R
    have hd : 0 < (m : ℝ)^2-4 := by linarith only [hs]
    have hE : (6 : ℝ)/((m : ℝ)^2-4) ≤ 1/10 := (div_le_iff₀ hd).2 (by linarith only [hs])
    have hI : (1 : ℝ)/(m : ℝ) ≤ 1/8 := (div_le_iff₀ hm0).2 (by linarith only [hm8R])
    rw [show leftError m = 6/((m : ℝ)^2-4) by simp [leftError, he]]
    linarith only [hE, hI]
  · have hI : (1 : ℝ)/(m : ℝ) ≤ 1/7 := (div_le_iff₀ hm0).2 (by linarith only [hm7])
    rw [show leftError m = 0 by simp [leftError, he]]
    linarith only [hI]

theorem polarA_pos (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : 0 < polarA a := by
  unfold polarA
  nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < 1+a by linarith)]

theorem originB_pos (a x : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1) :
    0 < originB a x := by
  unfold originB
  have hsub : 0 < 1-a := sub_pos.mpr ha1
  have hsq : 0 < (1-a)^2 := pow_pos hsub _
  have h := mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr hx1)
  nlinarith only [hsq, h]

theorem originB_geometry (a x : ℝ) : originB a x = (1-x^2)+(a-x)^2 := by
  unfold originB
  ring

theorem originD_geometry (a x : ℝ) : originD a x = x^2-(a-x)^2 := by
  unfold originD originB
  ring

theorem origin_geometry_of_polar_bound (m : ℕ) (a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1)
    (hpolar : 6*originB a x < (m : ℝ)*polarA a*originD a x) :
    0 < polarA a ∧ 0 < originB a x ∧ 0 < originD a x ∧ originD a x < 1 ∧
      a/2 < x ∧ originD a x ≤ x^2 ∧ 1-x^2 ≤ originB a x := by
  have hA := polarA_pos a ha0 ha1
  have hB := originB_pos a x ha0 ha1 hx1
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hD : 0 < originD a x := by
    by_contra! hd
    have hcoef : 0 ≤ (m : ℝ)*polarA a := mul_nonneg (by linarith) hA.le
    have h := mul_nonpos_of_nonneg_of_nonpos hcoef hd
    linarith only [h, hpolar, hB]
  have hD1 : originD a x < 1 := by unfold originD; linarith only [hB]
  have hx : a/2 < x := by
    by_contra! hh
    have h := mul_nonpos_of_nonneg_of_nonpos ha0.le (show 2*x-a ≤ 0 by linarith)
    have he : originD a x = a*(2*x-a) := by unfold originD originB; ring
    rw [he] at hD
    linarith only [hD, h]
  have hDr : originD a x ≤ x^2 := by rw [originD_geometry]; nlinarith only [sq_nonneg (a-x)]
  have hδB : 1-x^2 ≤ originB a x := by rw [originB_geometry]; nlinarith only [sq_nonneg (a-x)]
  exact ⟨hA, hB, hD, hD1, hx, hDr, hδB⟩

/-! ## The uniform origin estimate and the final numerical contradiction -/

/-- The core analytical estimate, equation (api-combined-origin). -/
theorem uniform_origin_bound (m : ℕ) (a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1)
    (hpolar : 6*originB a x < (m : ℝ)*polarA a*originD a x) :
    originD a x*(originMoment (m : ℝ) a x-1) ≤ (24/5)*originB a x := by
  let A := polarA a
  let B := originB a x
  let D := originD a x
  let M : ℝ := (m : ℝ)
  rcases origin_geometry_of_polar_bound m a x hm ha0 ha1 hx1 hpolar with
    ⟨hA, hB, hD, hD1, hx, hDr, hδB⟩
  change 0 < A at hA
  change 0 < B at hB
  change 0 < D at hD
  change D < 1 at hD1
  change D ≤ x^2 at hDr
  change 1-x^2 ≤ B at hδB
  change 6*B < M*A*D at hpolar
  change D*(originMoment M a x-1) ≤ (24/5)*B
  have hx0 : 0 < x := by linarith only [ha0, hx]
  have hM5 : 5 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hM0 : 0 < M := by linarith
  have hLeft := uniform_left_geometry m x D B hm hx0.le hx1 hD.le hDr hδB
  by_cases hax : a ≤ x
  · have hG := originMoment_le_left M a x hM5 ha0.le hax hx1
    calc
      _ ≤ D*(leftMoment M x-1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hG 1) hD.le
      _ ≤ (3+leftError m)*B := hLeft
      _ ≤ _ := mul_le_mul_of_nonneg_right (left_coeff_le m hm) hB.le
  · have hxa : x < a := lt_of_not_ge hax
    let z : ℝ := (a-x)/x
    have hz0 : 0 < z := div_pos (sub_pos.mpr hxa) hx0
    have hz1 : z < 1 := by
      dsimp [z]
      apply (div_lt_iff₀ hx0).2
      linarith only [hx]
    have hAB : A < B := by
      dsimp [A, B, polarA, originB]
      nlinarith only [mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr hxa)]
    have hτ : 6 < M*D := by
      by_contra! hn
      have h := mul_le_mul_of_nonneg_right hn hA.le
      nlinarith only [h, hAB, hpolar]
    have hM7 : 7 ≤ m := by
      have hM6 : 6 < M := lt_trans hτ (by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hD1 hM0)
      have hnat : 6 < m := by dsimp [M] at hM6; exact_mod_cast hM6
      omega
    have hM7R : 7 ≤ M := by dsimp [M]; exact_mod_cast hM7
    have hz_eq : x*z = a-x := by dsimp [z]; field_simp [ne_of_gt hx0]
    have hzs : x^2*z^2 = (a-x)^2 := by
      calc
        _ = (x*z)^2 := by ring
        _ = _ := by rw [hz_eq]
    have hBz : B=momentQuad (x^2) z := by
      unfold momentQuad
      rw [hzs]
      exact originB_geometry a x
    have hDz : D=x^2*(1-z^2) := by
      change originD a x = _
      rw [originD_geometry]
      nlinarith only [hzs]
    have hTail := tailMoment_scaled_le M (x^2) z B D (by linarith only [hM7R] : 6 ≤ M)
      (by positivity) (sq_le_one_of_mem x hx0.le hx1) hz0 hz1 hBz hDz hB hτ.le
    have hSplit : originMoment M a x-leftMoment M x=tailMoment M (x^2) z :=
      originMoment_sub_left_eq_tail M a x hM5 (ne_of_gt hx0)
    calc
      _ = D*(leftMoment M x-1)+D*tailMoment M (x^2) z := by rw [← hSplit]; ring
      _ ≤ (3+leftError m)*B+(3/2)*(1+1/M)*B := add_le_add hLeft hTail
      _ = (3+leftError m+(3/2)*(1+1/M))*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (tail_coeff_le m hM7) hB.le

/-- Once the strict polar bound is established, the raw origin inequality is impossible. -/
theorem origin_inequality_impossible_of_polar_bound (m : ℕ) (a x : ℝ) (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx1 : x ≤ 1)
    (hpolar : 6*originB a x < (m : ℝ)*polarA a*originD a x)
    (horigin : (m : ℝ)*polarA a+a*x ≤ (1-x^2)/(2*(m : ℝ))+originMoment (m : ℝ) a x) :
    False := by
  let M : ℝ := (m : ℝ)
  let A := polarA a
  let B := originB a x
  let D := originD a x
  let δ : ℝ := 1-x^2
  let G := originMoment M a x
  rcases origin_geometry_of_polar_bound m a x hm ha0 ha1 hx1 hpolar with
    ⟨hA, hB, hD, hD1, hx, hDr, hδB⟩
  have hG := uniform_origin_bound m a x hm ha0 ha1 hx1 hpolar
  change 0 < A at hA
  change 0 < B at hB
  change 0 < D at hD
  change D < 1 at hD1
  change δ ≤ B at hδB
  change D*(G-1) ≤ (24/5)*B at hG
  change 6*B < M*A*D at hpolar
  change M*A+a*x ≤ δ/(2*M)+G at horigin
  have hM5 : 5 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hM0 : 0 < M := by linarith
  have hx0 : 0 ≤ x := by linarith only [hx,ha0]
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (sq_le_one_of_mem x hx0 hx1)
  have hax : a*x=1-(A+B)/2 := by dsimp [A,B,polarA,originB]; ring
  have h₁ : (M-1/2)*A ≤ G-1+B/2+δ/(2*M) := by nlinarith only [horigin,hax]
  have hmul := mul_le_mul_of_nonneg_right h₁ hD.le
  have hδfrac : δ/(2*M) ≤ B/10 := by
    apply (div_le_iff₀ (show 0 < 2*M by positivity)).2
    nlinarith only [hδB, mul_nonneg hB.le (sub_nonneg.mpr hM5)]
  have hrest : 0 ≤ B/2+δ/(2*M) := by positivity
  have hrestD : D*(B/2+δ/(2*M)) ≤ B/2+δ/(2*M) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1.le hrest
  have hu : (M-1/2)*A*D ≤ (27/5)*B := by
    have hl : (M-1/2)*A*D ≤ D*(G-1)+(B/2+δ/(2*M)) := by
      nlinarith only [hmul,hrestD]
    linarith only [hl,hG,hδfrac]
  have hcoef : (9/10)*M ≤ M-1/2 := by linarith only [hM5]
  have hlower := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hA.le hD.le)
  have hstrict := mul_lt_mul_of_pos_left hpolar (by norm_num : (0:ℝ) < 9/10)
  have hl : (27/5)*B < (M-1/2)*A*D := by nlinarith only [hlower,hstrict]
  exact (not_lt_of_ge hu) hl

open Set

/-! ## A nonsingular proof of the hyperbolic estimate -/

private def hyperRadius (u : ℝ) : ℝ := Real.sqrt (u^2+9)

private def hyperExp (u : ℝ) : ℝ := Real.exp (hyperRadius u-3)

private def hyperY (u : ℝ) : ℝ := u*hyperExp u

private def hyperYprime (u : ℝ) : ℝ := hyperExp u*(1+u^2/hyperRadius u)

private def hyperRemainder (u : ℝ) : ℝ :=
  hyperExp u*(u*(hyperRadius u-3)*(2*hyperRadius u-3)/hyperRadius u^3)

private theorem hyperRadius_sq (u : ℝ) : hyperRadius u ^ 2 = u^2+9 := by
  unfold hyperRadius
  exact Real.sq_sqrt (by positivity)

private theorem hyperRadius_ge_three (u : ℝ) : 3 ≤ hyperRadius u := by
  have h0 : 0 ≤ hyperRadius u := by unfold hyperRadius; exact Real.sqrt_nonneg _
  have hs := hyperRadius_sq u
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < 3+hyperRadius u by linarith)
  nlinarith only [hs, hp, sq_nonneg u]

private theorem hyperRadius_pos (u : ℝ) : 0 < hyperRadius u :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (hyperRadius_ge_three u)

private theorem hyperRadius_zero : hyperRadius 0 = 3 := by
  have hsq : hyperRadius 0 ^ 2 = 9 := by simpa using hyperRadius_sq 0
  nlinarith only [hsq, hyperRadius_ge_three 0, sq_nonneg (hyperRadius 0-3)]

private theorem hyperRadius_deriv (u : ℝ) :
    HasDerivAt hyperRadius (u/hyperRadius u) u := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hq : HasDerivAt (fun t : ℝ => t^2+9) (2*u) u := by
    convert! (hid.fun_pow 2).add_const (9 : ℝ) using 1
    ring
  have hd := hq.sqrt (show u^2+9 ≠ 0 by positivity)
  have hn : Real.sqrt (u^2+9) ≠ 0 := ne_of_gt (hyperRadius_pos u)
  unfold hyperRadius
  convert! hd using 1
  field_simp [hn]

private theorem hyperExp_deriv (u : ℝ) :
    HasDerivAt hyperExp (hyperExp u*(u/hyperRadius u)) u := by
  unfold hyperExp
  exact ((hyperRadius_deriv u).sub_const 3).exp

private theorem hyperY_deriv (u : ℝ) : HasDerivAt hyperY (hyperYprime u) u := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hd := hid.mul (hyperExp_deriv u)
  unfold hyperY hyperYprime
  convert! hd using 1
  ring

private theorem hyper_deriv_algebra (u R : ℝ) (hR : R ≠ 0) (hRsq : R^2=u^2+9) :
    (u/R)*(1+u^2/R)+(2*u*R-u^2*(u/R))/R^2 =
      u+u*(R-3)*(2*R-3)/R^3 := by
  have hh : (u/R)*(1+u^2/R)+(2*u*R-u^2*(u/R))/R^2-u =
      u*(R-3)*(2*R-3)/R^3 := by
    apply (eq_div_iff (pow_ne_zero 3 hR)).2
    calc
      _ = 3*u*R^2+u^3*R-u^3-u*R^3 := by field_simp [hR]; ring
      _ = _ := by
        have hp := congrArg (fun t : ℝ => u*(1-R)*t) hRsq
        nlinarith only [hp]
  linarith only [hh]

private theorem hyperYprime_deriv (u : ℝ) :
    HasDerivAt hyperYprime (hyperY u+hyperRemainder u) u := by
  let R := hyperRadius u
  let E := hyperExp u
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hp : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
    convert! hid.fun_pow 2 using 1
    ring
  have hq : HasDerivAt (fun t : ℝ => 1+t^2/hyperRadius t)
      ((2*u*R-u^2*(u/R))/R^2) u :=
    (hp.div (hyperRadius_deriv u) (ne_of_gt (hyperRadius_pos u))).const_add 1
  have h := (hyperExp_deriv u).mul hq
  change HasDerivAt hyperYprime
    ((E*(u/R))*(1+u^2/R)+E*((2*u*R-u^2*(u/R))/R^2)) u at h
  have heq : (E*(u/R))*(1+u^2/R)+E*((2*u*R-u^2*(u/R))/R^2) =
      hyperY u+hyperRemainder u := by
    have ha := hyper_deriv_algebra u R (ne_of_gt (hyperRadius_pos u)) (hyperRadius_sq u)
    calc
      _ = E*((u/R)*(1+u^2/R)+(2*u*R-u^2*(u/R))/R^2) := by ring
      _ = E*(u+u*(R-3)*(2*R-3)/R^3) := by rw [ha]
      _ = _ := by unfold hyperY hyperRemainder; dsimp [R,E]; ring
  rw [heq] at h
  exact h

private theorem hyperRemainder_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ hyperRemainder u := by
  have hR := hyperRadius_ge_three u
  have h1 : 0 ≤ hyperRadius u-3 := sub_nonneg.mpr hR
  have h2 : 0 ≤ 2*hyperRadius u-3 := by linarith only [hR]
  unfold hyperRemainder hyperExp
  exact mul_nonneg (Real.exp_nonneg _)
    (div_nonneg (mul_nonneg (mul_nonneg hu h1) h2) (pow_nonneg (hyperRadius_pos u).le _))

private theorem increasing_from_zero (f f' : ℝ → ℝ)
    (hd : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hn : ∀ u : ℝ, 0 ≤ u → 0 ≤ f' u) (u : ℝ) (hu : 0 ≤ u) : f 0 ≤ f u := by
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro t ht
    have ht' : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
    rw [(hd t).deriv]
    exact hn t ht'
  exact hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp)
    (show u ∈ Set.Ici (0 : ℝ) from hu) hu

private def hyperK (u : ℝ) : ℝ := Real.exp u*(hyperYprime u-hyperY u)

private theorem hyperK_deriv (u : ℝ) :
    HasDerivAt hyperK (Real.exp u*hyperRemainder u) u := by
  have h := (Real.hasDerivAt_exp u).mul ((hyperYprime_deriv u).sub (hyperY_deriv u))
  change HasDerivAt hyperK
    (Real.exp u*(hyperYprime u-hyperY u)+
      Real.exp u*(hyperY u+hyperRemainder u-hyperYprime u)) u at h
  convert! h using 1
  ring

private theorem hyper_difference_lower (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ hyperYprime u-hyperY u := by
  have h := increasing_from_zero hyperK (fun t => Real.exp t*hyperRemainder t)
    hyperK_deriv (fun t ht => mul_nonneg (Real.exp_nonneg t) (hyperRemainder_nonneg t ht)) u hu
  have h0 : hyperK 0 = 1 := by
    simp [hyperK, hyperYprime, hyperY, hyperExp, hyperRadius_zero]
  rw [h0] at h
  have he : Real.exp (-u)*Real.exp u = 1 := by rw [← Real.exp_add]; simp
  calc
    _ = Real.exp (-u)*1 := by ring
    _ ≤ Real.exp (-u)*hyperK u := mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = _ := by unfold hyperK; rw [← mul_assoc, he, one_mul]

private def hyperL (u : ℝ) : ℝ := Real.exp (-u)*hyperY u+(1/2:ℝ)*Real.exp ((-2:ℝ)*u)

private theorem hyperL_deriv (u : ℝ) :
    HasDerivAt hyperL (Real.exp (-u)*(hyperYprime u-hyperY u-Real.exp (-u))) u := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hn := hid.neg.exp
  have hm := ((hid.const_mul (-2 : ℝ)).exp).const_mul (1/2 : ℝ)
  have h := (hn.mul (hyperY_deriv u)).add hm
  change HasDerivAt hyperL
    (Real.exp (-u)*(-1)*hyperY u+Real.exp (-u)*hyperYprime u+
      (1/2 : ℝ)*(Real.exp ((-2 : ℝ)*u)*((-2 : ℝ)*1))) u at h
  have he : Real.exp ((-2 : ℝ)*u) = Real.exp (-u)*Real.exp (-u) := by
    rw [show (-2 : ℝ)*u=(-u)+(-u) by ring, Real.exp_add]
  rw [he] at h
  convert! h using 1
  ring

/-- The exponential majorant of sinh, with the constant 9 of the paper. -/
theorem sinh_le_radius_exp (u : ℝ) (hu : 0 ≤ u) :
    Real.sinh u ≤ u*Real.exp (Real.sqrt (u^2+9)-3) := by
  have h := increasing_from_zero hyperL
    (fun t => Real.exp (-t)*(hyperYprime t-hyperY t-Real.exp (-t))) hyperL_deriv
    (fun t ht => mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hyper_difference_lower t ht))) u hu
  have h0 : hyperL 0 = (1/2 : ℝ) := by norm_num [hyperL, hyperY]
  rw [h0] at h
  have he1 : Real.exp u*Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp u*Real.exp ((-2 : ℝ)*u) = Real.exp (-u) := by
    rw [← Real.exp_add, show u+(-2:ℝ)*u=-u by ring]
  have he : Real.exp u*hyperL u = hyperY u+(1/2:ℝ)*Real.exp (-u) := by
    unfold hyperL
    calc
      _ = (Real.exp u*Real.exp (-u))*hyperY u+
          (1/2:ℝ)*(Real.exp u*Real.exp ((-2:ℝ)*u)) := by ring
      _ = _ := by rw [he1, he2, one_mul]
  have hl := mul_le_mul_of_nonneg_left h (Real.exp_nonneg u)
  rw [he] at hl
  change Real.sinh u ≤ hyperY u
  rw [Real.sinh_eq]
  linarith only [hl]

/-! ## The polar quadratic and its small-degree estimate -/

def polarQ (a x t : ℝ) : ℝ :=
  a^2+2*a*polarA a*x*t+(polarA a)^2*t^2

def polarIntegral (m a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (polarQ a x t)^(m/2)

private theorem polarQ_nonneg (a x t : ℝ) (ha0 : 0 ≤ a) (hA : 0 ≤ polarA a)
    (hx0 : -1 ≤ x) (ht0 : 0 ≤ t) : 0 ≤ polarQ a x t := by
  have hpos : 0 ≤ 2*a*polarA a*t*(x+1) := by
    exact mul_nonneg (by positivity) (by linarith)
  unfold polarQ
  nlinarith only [hpos, sq_nonneg (a-polarA a*t)]

private theorem polarQ_le_square (a x t : ℝ) (ha0 : 0 ≤ a) (hA : 0 ≤ polarA a)
    (hx1 : x ≤ 1) (ht0 : 0 ≤ t) : polarQ a x t ≤ (a+polarA a*t)^2 := by
  have hpos : 0 ≤ 2*a*polarA a*t*(1-x) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hx1)
  unfold polarQ
  nlinarith only [hpos]

private theorem polar_integrand_cont (m a x : ℝ) (hm : 0 ≤ m) :
    Continuous (fun t : ℝ => (polarQ a x t)^(m/2)) := by
  have hq : Continuous (polarQ a x) := by unfold polarQ; fun_prop
  exact (Real.continuous_rpow_const (show 0 ≤ m/2 by positivity)).comp hq

private theorem rpow_square_half_nat (v : ℝ) (m : ℕ) (hv : 0 ≤ v) :
    (v^2)^((m : ℝ)/2) = v^m := by
  calc
    _ = (v^(2 : ℝ))^((m : ℝ)/2) := by rw [Real.rpow_two]
    _ = v^((2 : ℝ)*((m : ℝ)/2)) := (Real.rpow_mul hv _ _).symm
    _ = _ := by rw [show (2 : ℝ)*((m : ℝ)/2)=(m : ℝ) by ring, Real.rpow_natCast]

private theorem polarIntegral_le_affine (m : ℕ) (a x : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    polarIntegral (m : ℝ) a x ≤ ∫ t in (0 : ℝ)..1, (a+polarA a*t)^m := by
  have hA := polarA_pos a ha0 ha1
  have hf := polar_integrand_cont (m : ℝ) a x (by positivity)
  have hg : Continuous (fun t : ℝ => (a+polarA a*t)^m) := by fun_prop
  unfold polarIntegral
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
  intro t ht
  have hQ := polarQ_nonneg a x t ha0.le hA.le hx0 ht.1
  have hle := polarQ_le_square a x t ha0.le hA.le hx1 ht.1
  have hv : 0 ≤ a+polarA a*t := add_nonneg ha0.le (mul_nonneg hA.le ht.1)
  calc
    _ ≤ ((a+polarA a*t)^2)^((m : ℝ)/2) := Real.rpow_le_rpow hQ hle (by positivity)
    _ = _ := rpow_square_half_nat _ m hv

/-- A pointwise quartic mean bound for the four small natural exponents. -/
private theorem small_power_chord (m : ℕ) (v : ℝ) (hm0 : 1 ≤ m) (hm4 : m ≤ 4)
    (hv : 0 ≤ v) : v^m ≤ (1-(m : ℝ)/4)+((m : ℝ)/4)*v^4 := by
  have hm : m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
  rcases hm with h|h|h|h
  · subst m
    have hp := mul_nonneg (sq_nonneg (v-1)) (show 0 ≤ v^2+2*v+3 by positivity)
    norm_num
    nlinarith only [hp]
  · subst m
    norm_num
    nlinarith only [sq_nonneg (v^2-1)]
  · subst m
    have hp := mul_nonneg (sq_nonneg (v-1)) (show 0 ≤ 3*v^2+2*v+1 by positivity)
    norm_num
    nlinarith only [hp]
  · subst m
    norm_num

private theorem affine_small_power_lt_one (m : ℕ) (a : ℝ) (hm0 : 1 ≤ m) (hm4 : m ≤ 4)
    (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ t in (0 : ℝ)..1, (a+polarA a*t)^m) < 1 := by
  let c : ℝ := (m : ℝ)/4
  let f : ℝ → ℝ := fun t => (a+polarA a*t)^m
  let g : ℝ → ℝ := fun t => (1-c)+c*(a+polarA a*t)^4
  have hA := polarA_pos a ha0 ha1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 < c := by dsimp [c]; positivity
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t := by
    intro t ht
    exact small_power_chord m (a+polarA a*t) hm0 hm4
      (add_nonneg ha0.le (mul_nonneg hA.le ht.1))
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) hcomp
  have hgc : Continuous (fun _ : ℝ => 1-c) := continuous_const
  have hg4 : Continuous (fun t : ℝ => c*(a+polarA a*t)^4) := by fun_prop
  have hval : (∫ t in (0 : ℝ)..1, g t) =
      (1-c)+c*(∫ t in (0 : ℝ)..1, (a+polarA a*t)^4) := by
    change (∫ t in (0 : ℝ)..1, (1-c)+c*(a+polarA a*t)^4) = _
    rw [intervalIntegral.integral_add (hgc.intervalIntegrable 0 1) (hg4.intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp [smul_eq_mul]
  have hquartic : (∫ t in (0 : ℝ)..1, (a+polarA a*t)^4) < 1 :=
    quartic_polar_lt_one a ha0 ha1
  have hlt := mul_lt_mul_of_pos_left hquartic hc
  change (∫ t in (0 : ℝ)..1, f t) < 1
  calc
    _ ≤ (∫ t in (0 : ℝ)..1, g t) := hi
    _ = (1-c)+c*(∫ t in (0 : ℝ)..1, (a+polarA a*t)^4) := hval
    _ < _ := by linarith only [hlt]

theorem polar_small_degree_lt_one (m : ℕ) (a x : ℝ) (hm0 : 1 ≤ m) (hm4 : m ≤ 4)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    polarIntegral (m : ℝ) a x < 1 :=
  lt_of_le_of_lt (polarIntegral_le_affine m a x ha0 ha1 hx0 hx1)
    (affine_small_power_lt_one m a hm0 hm4 ha0 ha1)

/-! ## Strict exponential comparison and integration -/

def polarAlpha (m a : ℝ) : ℝ := m*polarA a/2

def polarExponent (m a x t : ℝ) : ℝ :=
  polarAlpha m a*((1+originD a x)*t-1)

def polarExponentialIntegral (m a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (polarExponent m a x t)

private theorem polarQ_affine_identity (a x t : ℝ) :
    polarQ a x t = 1+polarA a*((1+originD a x)*t-1)-(polarA a)^2*t*(1-t) := by
  unfold polarQ polarA originD originB
  ring

private theorem polar_exp_power (m a x t : ℝ) :
    (Real.exp (polarA a*((1+originD a x)*t-1)))^(m/2) = Real.exp (polarExponent m a x t) := by
  rw [← Real.exp_mul]
  unfold polarExponent polarAlpha
  congr 1
  ring

private theorem polar_pointwise_exp_le (m a x t : ℝ) (hm : 0 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (polarQ a x t)^(m/2) ≤ Real.exp (polarExponent m a x t) := by
  have hA := polarA_pos a ha0 ha1
  have hQ := polarQ_nonneg a x t ha0.le hA.le hx0 ht0
  have hgap : 0 ≤ (polarA a)^2*t*(1-t) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) ht0) (sub_nonneg.mpr ht1)
  have hmaj : polarQ a x t ≤ 1+polarA a*((1+originD a x)*t-1) := by
    rw [polarQ_affine_identity]
    linarith only [hgap]
  have h : polarQ a x t ≤ Real.exp (polarA a*((1+originD a x)*t-1)) :=
    le_trans hmaj (by
      simpa only [add_comm] using Real.add_one_le_exp (polarA a*((1+originD a x)*t-1)))
  calc
    _ ≤ (Real.exp (polarA a*((1+originD a x)*t-1)))^(m/2) :=
      Real.rpow_le_rpow hQ h (by positivity)
    _ = _ := polar_exp_power m a x t

private theorem polar_pointwise_exp_lt (m a x t : ℝ) (hm : 0 < m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (ht0 : 0 < t) (ht1 : t < 1) :
    (polarQ a x t)^(m/2) < Real.exp (polarExponent m a x t) := by
  have hA := polarA_pos a ha0 ha1
  have hQ := polarQ_nonneg a x t ha0.le hA.le hx0 ht0.le
  have hgap : 0 < (polarA a)^2*t*(1-t) :=
    mul_pos (mul_pos (pow_pos hA _) ht0) (sub_pos.mpr ht1)
  have hmaj : polarQ a x t < 1+polarA a*((1+originD a x)*t-1) := by
    rw [polarQ_affine_identity]
    linarith only [hgap]
  have h : polarQ a x t < Real.exp (polarA a*((1+originD a x)*t-1)) :=
    lt_of_lt_of_le hmaj (by
      simpa only [add_comm] using Real.add_one_le_exp (polarA a*((1+originD a x)*t-1)))
  calc
    _ < (Real.exp (polarA a*((1+originD a x)*t-1)))^(m/2) :=
      Real.rpow_lt_rpow hQ h (by positivity)
    _ = _ := polar_exp_power m a x t

private theorem polar_exp_cont (m a x : ℝ) :
    Continuous (fun t : ℝ => Real.exp (polarExponent m a x t)) := by
  unfold polarExponent
  fun_prop

theorem polarIntegral_lt_exponential (m a x : ℝ) (hm : 0 < m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) :
    polarIntegral m a x < polarExponentialIntegral m a x := by
  let f : ℝ → ℝ := fun t => (polarQ a x t)^(m/2)
  let g : ℝ → ℝ := fun t => Real.exp (polarExponent m a x t)
  have hf : Continuous f := polar_integrand_cont m a x hm.le
  have hg : Continuous g := polar_exp_cont m a x
  have hp : 0 < (∫ t in (0 : ℝ)..1, g t-f t) := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) (hg.sub hf).continuousOn
    · intro t ht
      exact sub_nonneg.mpr (polar_pointwise_exp_le m a x t hm.le ha0 ha1 hx0 ht.1.le ht.2)
    · refine ⟨(1/2 : ℝ), ?_, ?_⟩
      · constructor <;> norm_num
      · exact sub_pos.mpr (polar_pointwise_exp_lt m a x (1/2) hm ha0 ha1 hx0 (by norm_num) (by norm_num))
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1)] at hp
  change (∫ t in (0 : ℝ)..1, f t) < (∫ t in (0 : ℝ)..1, g t)
  linarith only [hp]

private theorem polarD_pos_of_raw (m a x : ℝ) (hm : 0 < m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hpolar : 1 ≤ polarIntegral m a x) :
    0 < originD a x := by
  have hStrict := lt_of_le_of_lt hpolar (polarIntegral_lt_exponential m a x hm ha0 ha1 hx0)
  have hA := polarA_pos a ha0 ha1
  have hα : 0 ≤ polarAlpha m a := by unfold polarAlpha; positivity
  by_contra! hd
  let f : ℝ → ℝ := fun t => Real.exp (polarExponent m a x t)
  have hf : Continuous f := polar_exp_cont m a x
  have hg : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ 1 := by
    intro t ht
    have hmul := mul_nonpos_of_nonneg_of_nonpos ht.1 hd
    have hinner : (1+originD a x)*t-1 ≤ 0 := by nlinarith only [hmul, ht.2]
    have harg : polarExponent m a x t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hinner
    change Real.exp (polarExponent m a x t) ≤ 1
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr harg
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) hcomp
  have hone : (∫ t in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp [smul_eq_mul]
  rw [hone] at hi
  change polarExponentialIntegral m a x ≤ 1 at hi
  exact (not_lt_of_ge hi) hStrict

private theorem affine_exp_scaled (c d : ℝ) :
    c*(∫ t in (0 : ℝ)..1, Real.exp (d+c*t)) = Real.exp (d+c)-Real.exp d := by
  have hsub : c*(∫ t in (0 : ℝ)..1, Real.exp (d+c*t)) =
      ∫ u in d..(d+c), Real.exp u := by
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) Real.exp c d)
  rw [hsub, integral_exp]

private theorem centered_exp_scaled (h η : ℝ) :
    (2*h)*(∫ t in (0 : ℝ)..1, Real.exp (-η-h+2*h*t)) =
      2*Real.exp (-η)*Real.sinh h := by
  rw [affine_exp_scaled (2*h) (-η-h), show -η-h+2*h=-η+h by ring,
    show -η-h=(-η)+(-h) by ring, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

/-! ## The strict polar bound -/

theorem strict_polar_bound (m a x : ℝ) (hm : 0 < m) (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : -1 ≤ x) (hx1 : x ≤ 1) (hpolar : 1 ≤ polarIntegral m a x) :
    6*originB a x < m*polarA a*originD a x := by
  let A := polarA a
  let B := originB a x
  let D := originD a x
  let α := polarAlpha m a
  let h : ℝ := α*(1+D)/2
  let η : ℝ := α*B/2
  have hA : 0 < A := polarA_pos a ha0 ha1
  have hB : 0 < B := originB_pos a x ha0 ha1 hx1
  have hD : 0 < D := polarD_pos_of_raw m a x hm ha0 ha1 hx0 hpolar
  have hBD : B=1-D := by dsimp [B,D,originD]; ring
  have hα : 0 < α := by change 0 < m*A/2; positivity
  have hh : 0 < h := by
    change 0 < α*(1+D)/2
    exact div_pos (mul_pos hα (by linarith)) (by norm_num)
  have hη : 0 < η := by
    change 0 < α*B/2
    exact div_pos (mul_pos hα hB) (by norm_num)
  have hI := lt_of_le_of_lt hpolar (polarIntegral_lt_exponential m a x hm ha0 ha1 hx0)
  have hcenter : polarExponentialIntegral m a x =
      ∫ t in (0 : ℝ)..1, Real.exp (-η-h+2*h*t) := by
    unfold polarExponentialIntegral
    apply intervalIntegral.integral_congr
    intro t _
    change Real.exp (α*((1+D)*t-1)) = Real.exp (-η-h+2*h*t)
    congr 1
    dsimp [η,h]
    rw [hBD]
    ring
  rw [hcenter] at hI
  have htwo : 0 < 2*h := by positivity
  have hscaled := mul_lt_mul_of_pos_left hI htwo
  rw [mul_one, centered_exp_scaled h η] at hscaled
  have hSinh : Real.sinh h ≤ h*Real.exp (hyperRadius h-3) := sinh_le_radius_exp h hh.le
  have hcmp : 2*h < (2*Real.exp (-η))*(h*Real.exp (hyperRadius h-3)) :=
    lt_of_lt_of_le hscaled (mul_le_mul_of_nonneg_left hSinh (by positivity))
  have heq : (2*Real.exp (-η))*(h*Real.exp (hyperRadius h-3)) =
      (2*h)*Real.exp (hyperRadius h-3-η) := by
    calc
      _ = (2*h)*(Real.exp (-η)*Real.exp (hyperRadius h-3)) := by ring
      _ = _ := by rw [← Real.exp_add, show -η+(hyperRadius h-3)=hyperRadius h-3-η by ring]
  rw [heq] at hcmp
  have he : 1 < Real.exp (hyperRadius h-3-η) := by
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_left hn htwo.le
    rw [mul_one] at ht
    exact (not_lt_of_ge ht) hcmp
  have harg : 0 < hyperRadius h-3-η := by
    apply Real.exp_lt_exp.mp
    simpa only [Real.exp_zero] using he
  have hrpos := hyperRadius_pos h
  have hsq : η^2+6*η < h^2 := by
    have hp := mul_pos (show 0 < hyperRadius h-(η+3) by linarith only [harg])
      (show 0 < hyperRadius h+(η+3) by linarith only [hrpos,hη])
    nlinarith only [hp, hyperRadius_sq h]
  have hdiff : h^2-η^2 = α^2*D := by
    dsimp [h,η]
    rw [hBD]
    ring
  have hηeq : 6*η=3*α*B := by dsimp [η]; ring
  have hstrict : 3*α*B < α^2*D := by nlinarith only [hsq,hdiff,hηeq]
  have hbound : 3*B < α*D := by
    by_contra! hn
    have hp := mul_le_mul_of_nonneg_left hn hα.le
    nlinarith only [hp,hstrict]
  change 6*B < m*A*D
  change 3*B < (m*A/2)*D at hbound
  nlinarith only [hbound]

/-! ## The scalar incompatibility, in every degree -/

/-- The two integral inequalities in the manuscript are incompatible. -/
theorem analytical_polar_origin_incompatibility (m : ℕ) (a x : ℝ) (hm : 1 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1)
    (hpolar : 1 ≤ polarIntegral (m : ℝ) a x)
    (horigin : (m : ℝ)*polarA a+a*x ≤
      (1-x^2)/(2*(m : ℝ))+originMoment (m : ℝ) a x) : False := by
  have hm5 : 5 ≤ m := by
    by_contra! hn
    have hm4 : m ≤ 4 := by omega
    exact (not_lt_of_ge hpolar) (polar_small_degree_lt_one m a x hm hm4 ha0 ha1 hx0 hx1)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp := strict_polar_bound (m : ℝ) a x hmR ha0 ha1 hx0 hx1 hpolar
  exact origin_inequality_impossible_of_polar_bound m a x hm5 ha0 ha1 hx1 hp horigin

/-! ## Insertion formula for omitted products -/

theorem weighted_omitted_sum_insert
    {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (a : ι) (v w : ι → R)
    (ha : a ∉ s) :
    (∑ i ∈ insert a s, w i *
      ∏ j ∈ (insert a s).erase i, v j) =
    w a*(∏ j ∈ s, v j) +
      v a*(∑ i ∈ s, w i *
        ∏ j ∈ s.erase i, v j) := by
  rw [Finset.sum_insert ha,
    Finset.erase_insert ha, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hai : a ≠ i := by
    intro e
    apply ha
    simpa [e] using hi
  have han : a ∉ s.erase i :=
    fun h => ha (Finset.mem_erase.mp h).2
  rw [Finset.erase_insert_of_ne hai,
    Finset.prod_insert han]
  ac_rfl

/-! ## Product defects, including factors that vanish -/

private theorem product_defect_two
    (s t : ℝ)
    (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - s^2)*t + s*(1 - t^2) ≤ 1 - (s*t)^2 := by
  have hst : s*t ≤ 1 := calc
    s*t ≤ 1*t := mul_le_mul_of_nonneg_right hs1 ht0
    _ ≤ 1 := by simpa using ht1
  have hp : 0 ≤ (1-s)*(1-t)*(1-s*t) :=
    mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hs1)
        (sub_nonneg.mpr ht1))
      (sub_nonneg.mpr hst)
  nlinarith only [hp]

theorem product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ v i) →
    (∀ i ∈ s, v i ≤ 1) →
    (∑ i ∈ s, (1-(v i)^2) *
      ∏ j ∈ s.erase i, v j)
      ≤ 1-(∏ i ∈ s, v i)^2 := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert a s ha ih =>
    intro h0 h1
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ v i :=
      fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∀ i ∈ s, v i ≤ 1 :=
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hp0 : 0 ≤ ∏ i ∈ s, v i :=
      Finset.prod_nonneg h0s
    have hp1 : (∏ i ∈ s, v i) ≤ 1 :=
      Finset.prod_le_one h0s h1s
    have he :
        (∑ i ∈ insert a s, (1-(v i)^2) *
          ∏ j ∈ (insert a s).erase i, v j) =
        (1-(v a)^2)*(∏ j ∈ s, v j) +
          v a*(∑ i ∈ s, (1-(v i)^2) *
            ∏ j ∈ s.erase i, v j) := by
      exact weighted_omitted_sum_insert s a v (fun i => 1-(v i)^2) ha
    rw [he, Finset.prod_insert ha]
    exact
      (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left
          (ih h0s h1s) ha0)).trans
        (product_defect_two (v a)
          (∏ i ∈ s, v i) ha1 hp0 hp1)

private theorem complex_omission_norm
    (z p : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p-z*p*(starRingEnd ℂ z)‖ =
      (1-‖z‖^2)*‖p‖ := by
  have hn : 0 ≤ 1-‖z‖^2 := by
    have ht := mul_nonneg (norm_nonneg z)
      (sub_nonneg.mpr hz)
    nlinarith only [hz, ht]
  calc
    _ = ‖p*(1-z*(starRingEnd ℂ z))‖ := by
      congr 1
      ring
    _ = ‖p*((1-‖z‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.mul_conj']
      push_cast
      ring
    _ = _ := by
      rw [Complex.norm_mul, Complex.norm_of_nonneg hn,
        mul_comm]

theorem complex_product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    (∑ i ∈ s,
      ‖(∏ j ∈ s.erase i, v j) -
        (∏ j ∈ s, v j)*(starRingEnd ℂ (v i))‖)
      ≤ 1-‖∏ i ∈ s, v i‖^2 := by
  calc
    _ = ∑ i ∈ s, (1-‖v i‖^2) *
        ∏ j ∈ s.erase i, ‖v j‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_prod_erase s v hi]
      rw [complex_omission_norm (v i)
        (∏ j ∈ s.erase i, v j) (hv i hi),
        Complex.norm_prod]
    _ ≤ 1-(∏ i ∈ s, ‖v i‖)^2 :=
      product_defect_le s (fun i => ‖v i‖)
        (fun i _ => norm_nonneg (v i)) hv
    _ = _ := by rw [Complex.norm_prod]

private theorem reciprocal_defect_norm
    (q p : ℂ) (hq : q ≠ 0) :
    ‖(q*p)*q-(q*p)/(starRingEnd ℂ q)‖ =
      ‖p-(q*p)*(starRingEnd ℂ q)‖ := by
  have hc : starRingEnd ℂ q ≠ 0 := by
    intro h
    apply hq
    apply norm_eq_zero.mp
    rw [← Complex.norm_conj q, h, norm_zero]
  have hn : ‖q‖ ≠ 0 :=
    fun h => hq (norm_eq_zero.mp h)
  have hu : ‖q/(starRingEnd ℂ q)‖ = 1 := by
    rw [Complex.norm_div, Complex.norm_conj, div_self hn]
  have he :
      (q*p)*q-(q*p)/(starRingEnd ℂ q) =
        (q/(starRingEnd ℂ q)) *
          ((q*p)*(starRingEnd ℂ q)-p) := by
    field_simp [hc]
  rw [he, Complex.norm_mul, hu, one_mul, norm_sub_rev]

theorem reciprocal_product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hv0 : ∀ i ∈ s, v i ≠ 0) :
    (∑ i ∈ s,
      ‖(∏ j ∈ s, v j)*v i -
        (∏ j ∈ s, v j)/(starRingEnd ℂ (v i))‖)
      ≤ 1-‖∏ i ∈ s, v i‖^2 := by
  calc
    _ = ∑ i ∈ s,
        ‖(∏ j ∈ s.erase i, v j) -
          (∏ j ∈ s, v j)*(starRingEnd ℂ (v i))‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_prod_erase s v hi]
      exact reciprocal_defect_norm (v i)
        (∏ j ∈ s.erase i, v j) (hv0 i hi)
    _ ≤ _ := complex_product_defect_le s v hv

def joinedProd {ι : Type*}
    (s : Finset ι) (z q : ι → ℂ) : ℂ :=
  (∏ j ∈ s, z j) * (∏ j ∈ s, q j)

def rootCofactor {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z q : ι → ℂ) (i : ι) : ℂ :=
  (∏ j ∈ s.erase i, z j) * (∏ j ∈ s, q j)

private theorem complex_prod_norm_le_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, v i‖ ≤ 1 := by
  rw [Complex.norm_prod]
  exact Finset.prod_le_one (fun i _ => norm_nonneg (v i)) hv

theorem joined_prod_norm_le_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z q : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1) :
    ‖joinedProd s z q‖ ≤ 1 := by
  unfold joinedProd
  rw [Complex.norm_mul]
  have hz' := complex_prod_norm_le_one s z hz
  have hq' := complex_prod_norm_le_one s q hq
  exact
    (mul_le_mul_of_nonneg_right hz'
      (norm_nonneg _)).trans (by simpa using hq')

theorem joined_product_defect_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z q : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0) :
    (∑ i ∈ s,
      ‖rootCofactor s z q i -
        joinedProd s z q * (starRingEnd ℂ (z i))‖)
      +
    (∑ i ∈ s,
      ‖joinedProd s z q * q i -
        joinedProd s z q / (starRingEnd ℂ (q i))‖)
      ≤ 1-‖joinedProd s z q‖^2 := by
  let Z : ℂ := ∏ j ∈ s, z j
  let Q : ℂ := ∏ j ∈ s, q j
  have hZN : ‖Z‖ ≤ 1 :=
    complex_prod_norm_le_one s z hz
  have hQN : ‖Q‖ ≤ 1 :=
    complex_prod_norm_le_one s q hq
  have hzEq :
      (∑ i ∈ s,
        ‖rootCofactor s z q i -
          joinedProd s z q * (starRingEnd ℂ (z i))‖)
      =
      (∑ i ∈ s,
        ‖(∏ j ∈ s.erase i, z j) -
          Z*(starRingEnd ℂ (z i))‖)*‖Q‖ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.norm_mul]
    congr 1
    change
      (∏ j ∈ s.erase i, z j)*Q -
        (Z*Q)*(starRingEnd ℂ (z i)) =
      ((∏ j ∈ s.erase i, z j) -
        Z*(starRingEnd ℂ (z i)))*Q
    ring
  have hqEq :
      (∑ i ∈ s,
        ‖joinedProd s z q * q i -
          joinedProd s z q / (starRingEnd ℂ (q i))‖)
      =
      ‖Z‖*(∑ i ∈ s,
        ‖Q*q i-Q/(starRingEnd ℂ (q i))‖) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.norm_mul]
    congr 1
    change (Z*Q)*q i-(Z*Q)/(starRingEnd ℂ (q i)) =
      Z*(Q*q i-Q/(starRingEnd ℂ (q i)))
    simp only [div_eq_mul_inv]
    ring
  have hZ :
      (∑ i ∈ s,
        ‖(∏ j ∈ s.erase i, z j) -
          Z*(starRingEnd ℂ (z i))‖)
        ≤ 1-‖Z‖^2 :=
    complex_product_defect_le s z hz
  have hQ :
      (∑ i ∈ s,
        ‖Q*q i-Q/(starRingEnd ℂ (q i))‖)
        ≤ 1-‖Q‖^2 :=
    reciprocal_product_defect_le s q hq hq0
  rw [hzEq, hqEq]
  unfold joinedProd
  rw [Complex.norm_mul]
  exact
    (add_le_add
      (mul_le_mul_of_nonneg_right hZ (norm_nonneg Q))
      (mul_le_mul_of_nonneg_left hQ (norm_nonneg Z))).trans
    (product_defect_two ‖Z‖ ‖Q‖ hZN
      (norm_nonneg Q) hQN)

/-! ## The centroid error decomposition -/

theorem centroid_error_decomposition
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m a : ℝ)
    (z q : ι → ℂ) (u : ℂ)
    (hm : 0 < m)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0)
    (hsum : (∑ i ∈ s, q i) = (m:ℂ)*u)
    (hcent :
      (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
      ((m:ℂ)/((m:ℂ)+1)) *
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*(m:ℂ)^2/((m:ℂ)+1)) :
    ∃ E : ℂ,
      (∑ i ∈ s, rootCofactor s z q i) =
        ((a:ℂ)*(m:ℂ)-((m:ℂ)+1)*u) *
          joinedProd s z q + E ∧
      ‖E‖ ≤ (m+1)/m*(1-‖joinedProd s z q‖^2) := by
  let J : ℂ := joinedProd s z q
  let S : ℂ := ∑ i ∈ s, rootCofactor s z q i
  let c : ℝ := m/(m+1)
  let b : ℂ := (a:ℂ)*(m:ℂ)^2/((m:ℂ)+1)
  let dz : ι → ℂ := fun i =>
    rootCofactor s z q i-J*(starRingEnd ℂ (z i))
  let dq : ι → ℂ := fun i =>
    J*q i-J/(starRingEnd ℂ (q i))
  let T : ℂ :=
    (c:ℂ)*(∑ i ∈ s, dz i)+(∑ i ∈ s, dq i)
  let E : ℂ :=
    S-((a:ℂ)*(m:ℂ)-((m:ℂ)+1)*u)*J
  have hnR : 0 < m+1 := by linarith only [hm]
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    exact div_nonneg hm.le hnR.le
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    apply (div_le_iff₀ hnR).2
    linarith
  have hcC : (c:ℂ) = (m:ℂ)/((m:ℂ)+1) := by
    dsimp only [c]
    push_cast
    rfl
  have hb :
      (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
        (c:ℂ)*(∑ i ∈ s, starRingEnd ℂ (z i)) =
      b := by
    rw [hcC]
    exact hcent
  have hdz :
      (∑ i ∈ s, dz i) =
        S-J*(∑ i ∈ s, starRingEnd ℂ (z i)) := by
    dsimp only [dz, S]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hdq :
      (∑ i ∈ s, dq i) =
        J*(∑ i ∈ s, q i) -
        J*(∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) := by
    simp only [dq, Finset.sum_sub_distrib,
      Finset.mul_sum, div_eq_mul_inv, one_mul]
  have hT_formula :
      T = (c:ℂ)*S+J*((m:ℂ)*u)-b*J := by
    dsimp only [T]
    rw [hdz, hdq, hsum, ← hb]
    ring
  have hT : ‖T‖ ≤ 1-‖J‖^2 := by
    have hz0 : 0 ≤ ∑ i ∈ s, ‖dz i‖ :=
      Finset.sum_nonneg (fun i _ => norm_nonneg (dz i))
    have hcz :
        c*(∑ i ∈ s, ‖dz i‖) ≤ ∑ i ∈ s, ‖dz i‖ := calc
      _ ≤ 1*(∑ i ∈ s, ‖dz i‖) :=
        mul_le_mul_of_nonneg_right hc1 hz0
      _ = _ := one_mul _
    calc
      ‖T‖ ≤
          ‖(c:ℂ)*(∑ i ∈ s, dz i)‖ +
          ‖∑ i ∈ s, dq i‖ := norm_add_le _ _
      _ = c*‖∑ i ∈ s, dz i‖ +
          ‖∑ i ∈ s, dq i‖ := by
        rw [Complex.norm_mul, Complex.norm_of_nonneg hc0]
      _ ≤ c*(∑ i ∈ s, ‖dz i‖) +
          (∑ i ∈ s, ‖dq i‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (norm_sum_le s dz) hc0)
          (norm_sum_le s dq)
      _ ≤ (∑ i ∈ s, ‖dz i‖) +
          (∑ i ∈ s, ‖dq i‖) :=
        add_le_add hcz (le_refl _)
      _ ≤ _ := joined_product_defect_le s z q hz hq hq0
  have hnC : (m:ℂ)+1 ≠ 0 := by
    intro h
    have hr : m+1 = 0 := by
      simpa using congrArg Complex.re h
    linarith only [hm, hr]
  have hEeq : (c:ℂ)*E = T := by
    rw [hT_formula, hcC]
    dsimp only [E, b]
    field_simp [hnC]
    ring
  rw [← hEeq, Complex.norm_mul,
    Complex.norm_of_nonneg hc0] at hT
  have hratio : 0 ≤ (m+1)/m := by positivity
  have hscale :=
    mul_le_mul_of_nonneg_left hT hratio
  have hprod : ((m+1)/m)*c = 1 := by
    dsimp only [c]
    field_simp [ne_of_gt hm, ne_of_gt hnR]
  rw [← mul_assoc, hprod, one_mul] at hscale
  refine ⟨E, ?_, ?_⟩
  · change S =
      ((a:ℂ)*(m:ℂ)-((m:ℂ)+1)*u)*J+E
    dsimp only [E]
    ring
  · exact hscale

/-! ## The quantitative origin estimate -/

private theorem norm_sq_components (v : ℂ) :
    ‖v‖^2 = v.re^2+v.im^2 := by
  rw [Complex.sq_norm]
  change v.re*v.re+v.im*v.im =
    v.re^2+v.im^2
  ring

theorem origin_vector_bound
    (m a : ℝ) (u J E : ℂ)
    (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hu : ‖u‖ ≤ 1)
    (hJ : ‖J‖ ≤ 1)
    (hE : ‖E‖ ≤ (m+1)/m*(1-‖J‖^2)) :
    ‖J*((1:ℂ)+(m:ℂ)*(a:ℂ)^2-(a:ℂ)*u)+(a:ℂ)*E‖
      ≤ 1+m*a^2-a*u.re+(1-u.re^2)/(2*m) := by
  let v : ℂ :=
    (1:ℂ)+(m:ℂ)*(a:ℂ)^2-(a:ℂ)*u
  let d : ℝ := 1+m*a^2-a*u.re
  let e : ℝ := (1-u.re^2)/(2*m)
  let r : ℝ := ‖J‖
  let k : ℝ := a*((m+1)/m)
  have hm0 : 0 < m := by linarith only [hm]
  have hk0 : 0 ≤ k := by
    dsimp only [k]
    positivity
  have hr1 : r ≤ 1 := hJ
  have hx : u.re ≤ 1 :=
    (Complex.re_le_norm u).trans hu
  have hu2 : u.re^2+u.im^2 ≤ 1 := by
    have hp := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 1+‖u‖ by positivity)
    nlinarith only [hp, norm_sq_components u]
  have hAx : 0 ≤ a*(1-u.re) :=
    mul_nonneg ha0.le (sub_nonneg.mpr hx)
  have hdge : m*a^2 ≤ d := by
    dsimp only [d]
    nlinarith only [ha1, hAx]
  have hd0 : 0 < d :=
    lt_of_lt_of_le (by positivity) hdge
  have he0 : 0 ≤ e := by
    dsimp only [e]
    apply div_nonneg
    · nlinarith only [hu2, sq_nonneg u.im]
    · positivity
  have hvre : v.re = d := by
    simp [v, d, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im]
  have hvim : v.im = -a*u.im := by
    simp [v, pow_two, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  have hvsq : ‖v‖^2 = d^2+a^2*u.im^2 := by
    rw [norm_sq_components v, hvre, hvim]
    ring
  have heq : 2*m*e = 1-u.re^2 := by
    dsimp only [e]
    field_simp [ne_of_gt hm0]
  have heq' : 2*(m*a^2)*e = a^2*(1-u.re^2) := calc
    _ = a^2*(2*m*e) := by ring
    _ = _ := by rw [heq]
  have hp := mul_nonneg (sub_nonneg.mpr hdge) he0
  have hy : u.im^2 ≤ 1-u.re^2 := by
    nlinarith only [hu2]
  have hpy := mul_le_mul_of_nonneg_left hy (sq_nonneg a)
  have hsq : ‖v‖^2 ≤ (d+e)^2 := by
    nlinarith only [hvsq, heq', hp, hpy, sq_nonneg e]
  have hvupper : ‖v‖ ≤ d+e := by
    by_contra! h
    have hp' :
        0 < (‖v‖-(d+e))*(‖v‖+(d+e)) :=
      mul_pos (sub_pos.mpr h)
        (by linarith only [norm_nonneg v, hd0, he0])
    nlinarith only [hp', hsq]

  -- The lower estimate needed to absorb the product defect.
  have hbase :
      2*a*(m+1) ≤ m*(1+m*a^2-a) := by
    have h1 : 0 ≤ m-4 := by linarith only [hm]
    have h2 : 0 ≤ (m-2)*a :=
      mul_nonneg (by linarith only [hm]) ha0.le
    nlinarith only [sq_nonneg (m*a-2), h1, h2]
  have hk_eq : m*(2*k) = 2*a*(m+1) := by
    dsimp only [k]
    field_simp [ne_of_gt hm0]
  have h2k : 2*k ≤ 1+m*a^2-a := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hm0
    nlinarith only [hh, hbase, hk_eq]
  have hdlo : 1+m*a^2-a ≤ d := by
    dsimp only [d]
    nlinarith only [hAx]
  have hvlo := Complex.re_le_norm v
  rw [hvre] at hvlo
  have hC : 2*k ≤ ‖v‖ :=
    h2k.trans (hdlo.trans hvlo)
  have hkr : k*(1+r) ≤ ‖v‖ := calc
    _ ≤ k*2 :=
      mul_le_mul_of_nonneg_left
        (by linarith only [hr1]) hk0
    _ = 2*k := by ring
    _ ≤ _ := hC
  have hr_bound : r*‖v‖+k*(1-r^2) ≤ ‖v‖ := by
    have hh :=
      mul_nonneg (sub_nonneg.mpr hr1)
        (sub_nonneg.mpr hkr)
    nlinarith only [hh]
  have hEa : a*‖E‖ ≤ k*(1-r^2) := by
    simpa only [k, r, mul_assoc] using
      mul_le_mul_of_nonneg_left hE ha0.le
  change ‖J*v+(a:ℂ)*E‖ ≤ d+e
  calc
    _ ≤ ‖J*v‖+‖(a:ℂ)*E‖ := norm_add_le _ _
    _ = r*‖v‖+a*‖E‖ := by
      rw [Complex.norm_mul, Complex.norm_mul,
        Complex.norm_of_nonneg ha0.le]
    _ ≤ r*‖v‖+k*(1-r^2) :=
      add_le_add (le_refl _) hEa
    _ ≤ ‖v‖ := hr_bound
    _ ≤ _ := hvupper

/-! ## Combination with the two origin identities -/

theorem origin_linear_bound_from_identities
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m a : ℝ)
    (z q : ι → ℂ) (u τ I F1 : ℂ)
    (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0)
    (hu : ‖u‖ ≤ 1)
    (hτ : ‖τ‖ = 1)
    (hsum : (∑ i ∈ s, q i) = (m:ℂ)*u)
    (hcent :
      (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
      ((m:ℂ)/((m:ℂ)+1)) *
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*(m:ℂ)^2/((m:ℂ)+1))
    (hI :
      I = (τ/((m:ℂ)+1))*joinedProd s z q)
    (hF :
      F1 = (τ/((m:ℂ)+1)) *
        (joinedProd s z q +
          (a:ℂ)*(∑ i ∈ s, rootCofactor s z q i))) :
    ‖F1+(a:ℂ)*(m:ℂ)*u*I‖ ≤
      (1+m*a^2-a*u.re+(1-u.re^2)/(2*m))/(m+1) := by
  have hm0 : 0 < m := by linarith only [hm]
  obtain ⟨E, hS, hE⟩ :=
    centroid_error_decomposition s m a z q u
      hm0 hz hq hq0 hsum hcent
  have hV := origin_vector_bound m a u
    (joinedProd s z q) E hm ha0 ha1 hu
    (joined_prod_norm_le_one s z q hz hq) hE
  have hcomb :
      F1+(a:ℂ)*(m:ℂ)*u*I =
        (τ/((m:ℂ)+1)) *
        (joinedProd s z q *
          ((1:ℂ)+(m:ℂ)*(a:ℂ)^2-(a:ℂ)*u) +
          (a:ℂ)*E) := by
    rw [hF, hI, hS]
    ring
  have hn_norm : ‖(m:ℂ)+1‖ = m+1 := by
    calc
      _ = ‖((m+1:ℝ):ℂ)‖ := by
        congr 1
        push_cast
        rfl
      _ = _ := Complex.norm_of_nonneg
        (by linarith only [hm])
  rw [hcomb, Complex.norm_mul, Complex.norm_div,
    hτ, hn_norm]
  calc
    _ ≤ (1/(m+1)) *
        (1+m*a^2-a*u.re+(1-u.re^2)/(2*m)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring

/-! ## Finite arithmetic means -/

def finiteMean {ι : Type*}
    (s : Finset ι) (v : ι → ℝ) : ℝ :=
  (∑ i ∈ s, v i)/(s.card:ℝ)

theorem finiteMean_nonneg
    {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    0 ≤ finiteMean s v := by
  unfold finiteMean
  exact div_nonneg (Finset.sum_nonneg hv) (by positivity)

theorem finiteMean_mul_card
    {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card) :
    (s.card:ℝ)*finiteMean s v = ∑ i ∈ s, v i := by
  have hsR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  unfold finiteMean
  field_simp [ne_of_gt hsR]

/-! ## Elementary power inequality -/

private theorem power_tangent
    (k : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k:ℝ)+1)*x^k*y ≤
      y^(k+1)+(k:ℝ)*x^(k+1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 : 0 ≤ ((k:ℝ)+1)*x^k*(y-x)^2 :=
      mul_nonneg
        (mul_nonneg (by positivity) (pow_nonneg hx k))
        (sq_nonneg (y-x))
    simp only [Nat.cast_succ, pow_succ] at h1 ⊢
    nlinarith only [h1, h2]

private theorem mean_product_transition
    (k : ℕ) (a x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmean : ((k:ℝ)+1)*y = (k:ℝ)*x+a) :
    a*x^k ≤ y^(k+1) := by
  have ht := power_tangent k x y hx hy
  have hm := congrArg (fun t : ℝ => x^k*t) hmean
  simp only [pow_succ] at ht ⊢
  nlinarith only [ht, hm]

private theorem mean_omission_transition
    (k : ℕ) (a x y : ℝ)
    (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hmean : ((k:ℝ)+1)*y = (k:ℝ)*x+a) :
    x^k+a*((k:ℝ)*x^(k-1)) ≤
      ((k:ℝ)+1)*y^k := by
  cases k with
  | zero =>
    omega
  | succ l =>
    have ht := power_tangent l x y hx hy
    have ht' := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ ((l:ℝ)+2) by positivity)
    have hmul :=
      congrArg
        (fun t : ℝ => ((l:ℝ)+1)*x^l*t)
        hmean
    simp only [Nat.cast_succ, Nat.succ_sub_one,
      pow_succ] at hmul ht' ⊢
    nlinarith only [ht', hmul]

/-! ## AM-GM and the required Maclaurin inequality -/

theorem product_and_omission_le_mean
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ v i) →
    (∏ i ∈ s, v i) ≤ (finiteMean s v)^s.card ∧
    (∑ i ∈ s, ∏ j ∈ s.erase i, v j) ≤
      (s.card:ℝ)*(finiteMean s v)^(s.card-1) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp [finiteMean]
  | @insert a s ha ih =>
    intro h0
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ v i :=
      fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    by_cases hs0 : s.card = 0
    · have hs : s = ∅ := Finset.card_eq_zero.mp hs0
      subst s
      simp [finiteMean]
    · let k : ℕ := s.card
      let x : ℝ := finiteMean s v
      let y : ℝ := finiteMean (insert a s) v
      have hk : 0 < k := Nat.pos_of_ne_zero hs0
      have hcard : (insert a s).card = k+1 := by
        simp [k, ha]
      have hx : 0 ≤ x := finiteMean_nonneg s v h0s
      have hy : 0 ≤ y :=
        finiteMean_nonneg (insert a s) v h0
      have hxs : (k:ℝ)*x = ∑ i ∈ s, v i :=
        finiteMean_mul_card s v hk
      have hys :
          ((k:ℝ)+1)*y = v a+∑ i ∈ s, v i := by
        have hY :=
          finiteMean_mul_card (insert a s) v
            (by rw [hcard]; omega)
        rw [hcard, Nat.cast_add, Nat.cast_one,
          Finset.sum_insert ha] at hY
        exact hY
      have hmean :
          ((k:ℝ)+1)*y = (k:ℝ)*x+v a := by
        rw [hys, hxs]
        ring
      have hbase := ih h0s
      have he :
          (∑ i ∈ insert a s,
            ∏ j ∈ (insert a s).erase i, v j) =
          (∏ j ∈ s, v j) +
            v a*(∑ i ∈ s, ∏ j ∈ s.erase i, v j) := by
        simpa using weighted_omitted_sum_insert s a v
          (fun _ => (1:ℝ)) ha
      constructor
      · rw [Finset.prod_insert ha, hcard]
        change v a*(∏ i ∈ s, v i) ≤ y^(k+1)
        exact
          (mul_le_mul_of_nonneg_left
            hbase.1 ha0).trans
          (mean_product_transition k (v a) x y
            hx hy hmean)
      · rw [he, hcard, Nat.cast_add, Nat.cast_one]
        change
          (∏ i ∈ s, v i) +
            v a*(∑ i ∈ s, ∏ j ∈ s.erase i, v j)
          ≤ ((k:ℝ)+1)*y^k
        calc
          _ ≤ x^k+v a*((k:ℝ)*x^(k-1)) :=
            add_le_add hbase.1
              (mul_le_mul_of_nonneg_left hbase.2 ha0)
          _ ≤ _ :=
            mean_omission_transition k (v a) x y
              hk hx hy hmean

/-! ## Quadratic mean inequality by the variance identity -/

theorem finiteMean_sq_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card) :
    (finiteMean s v)^2 ≤
      finiteMean s (fun i => (v i)^2) := by
  let x : ℝ := finiteMean s v
  have hmR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  have hsum : (s.card:ℝ)*x = ∑ i ∈ s, v i :=
    finiteMean_mul_card s v hs
  have hvar : 0 ≤ ∑ i ∈ s, (v i-x)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (v i-x))
  have he :
      (∑ i ∈ s, (v i-x)^2) =
      (∑ i ∈ s, (v i)^2) -
        (2*x)*(∑ i ∈ s, v i) +
        (s.card:ℝ)*x^2 := by
    calc
      _ = ∑ i ∈ s,
          ((v i)^2-(2*x)*v i+x^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,
          Finset.sum_sub_distrib,
          ← Finset.mul_sum s v (2*x),
          Finset.sum_const]
        simp [nsmul_eq_mul]
  rw [he, ← hsum] at hvar
  change x^2 ≤ (∑ i ∈ s, (v i)^2)/(s.card:ℝ)
  apply (le_div_iff₀ hmR).2
  nlinarith only [hvar]

theorem product_le_square_mean_rpow
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∏ i ∈ s, v i) ≤
      (finiteMean s (fun i => (v i)^2))^
        ((s.card:ℝ)/2) := by
  let x : ℝ := finiteMean s v
  have hx : 0 ≤ x := finiteMean_nonneg s v hv
  calc
    _ ≤ x^s.card :=
      (product_and_omission_le_mean s v hv).1
    _ = (x^2)^((s.card:ℝ)/2) :=
      (rpow_square_half_nat x s.card hx).symm
    _ ≤ _ :=
      Real.rpow_le_rpow
        (sq_nonneg x)
        (finiteMean_sq_le s v hs)
        (by positivity)

theorem omitted_products_le_square_mean
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ)
    (hs : 0 < s.card)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, ∏ j ∈ s.erase i, v j) ≤
      (s.card:ℝ) *
        (finiteMean s (fun i => (v i)^2))^
          (((s.card:ℝ)-1)/2) := by
  let x : ℝ := finiteMean s v
  have hx : 0 ≤ x := finiteMean_nonneg s v hv
  have hcard1 : (1:ℝ) ≤ (s.card:ℝ) := by
    exact_mod_cast (show 1 ≤ s.card by omega)
  have hcast :
      ((s.card-1:ℕ):ℝ) = (s.card:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ s.card by omega),
      Nat.cast_one]
  calc
    _ ≤ (s.card:ℝ)*x^(s.card-1) :=
      (product_and_omission_le_mean s v hv).2
    _ = (s.card:ℝ)*(x^2)^(((s.card:ℝ)-1)/2) := by
      rw [← hcast, rpow_square_half_nat x (s.card-1) hx]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow
          (sq_nonneg x)
          (finiteMean_sq_le s v hs)
          (by linarith only [hcard1]))
        (by positivity)

/-! ## Complex affine factors -/

private theorem affine_norm_squared
    (c d : ℝ) (z : ℂ) :
    ‖(c:ℂ)+(d:ℂ)*z‖^2 =
      c^2+2*c*d*z.re+d^2*‖z‖^2 := by
  rw [norm_sq_components ((c:ℂ)+(d:ℂ)*z), norm_sq_components z]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

theorem mean_q_norm_le_one
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    ‖u‖ ≤ 1 := by
  have hmR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  have h := norm_sum_le s q
  rw [hsum, Complex.norm_mul,
    Complex.norm_of_nonneg hmR.le] at h
  have hS : (∑ i ∈ s, ‖q i‖) ≤ (s.card:ℝ) := calc
    _ ≤ ∑ i ∈ s, (1:ℝ) := Finset.sum_le_sum hq
    _ = _ := by simp
  have hh := h.trans hS
  by_contra! he
  have hp := mul_lt_mul_of_pos_left he hmR
  nlinarith only [hh, hp]

theorem affine_square_mean_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ)
    (c d : ℝ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    finiteMean s
      (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖^2)
      ≤ c^2+2*c*d*u.re+d^2 := by
  have hmR : (0:ℝ) < (s.card:ℝ) := by
    exact_mod_cast hs
  have hRe : (∑ i ∈ s, (q i).re) =
      (s.card:ℝ)*u.re := by
    rw [← Complex.re_sum s q, hsum]
    simp [Complex.mul_re]
  have hpoint (i : ι) (hi : i ∈ s) :
      ‖(c:ℂ)+(d:ℂ)*q i‖^2 ≤
        c^2+2*c*d*(q i).re+d^2 := by
    have hq2 : ‖q i‖^2 ≤ 1 := by
      have hp :=
        mul_nonneg (sub_nonneg.mpr (hq i hi))
          (show 0 ≤ 1+‖q i‖ by positivity)
      nlinarith only [hp]
    rw [affine_norm_squared]
    have hh :=
      mul_le_mul_of_nonneg_left hq2 (sq_nonneg d)
    nlinarith only [hh]
  have hSum :
      (∑ i ∈ s, ‖(c:ℂ)+(d:ℂ)*q i‖^2) ≤
      (∑ i ∈ s, (c^2+2*c*d*(q i).re+d^2)) :=
    Finset.sum_le_sum hpoint
  have hEq :
      (∑ i ∈ s, (c^2+2*c*d*(q i).re+d^2)) =
        (s.card:ℝ)*(c^2+2*c*d*u.re+d^2) := by
    rw [Finset.sum_add_distrib,
      Finset.sum_add_distrib,
      ← Finset.mul_sum s
        (fun i => (q i).re) (2*c*d),
      Finset.sum_const, Finset.sum_const, hRe]
    simp [nsmul_eq_mul]
    ring
  rw [hEq] at hSum
  unfold finiteMean
  apply (div_le_iff₀ hmR).2
  nlinarith only [hSum]

/-! ## The two finite bounds used in the polar-origin argument -/

theorem affine_product_norm_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ)
    (c d : ℝ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    ‖∏ i ∈ s, ((c:ℂ)+(d:ℂ)*q i)‖ ≤
      (c^2+2*c*d*u.re+d^2)^((s.card:ℝ)/2) := by
  rw [Complex.norm_prod]
  have hp :=
    product_le_square_mean_rpow s
      (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖) hs
      (fun i _ => norm_nonneg _)
  have hm :=
    affine_square_mean_le s q c d u hs hq hsum
  have h0 :
      0 ≤ finiteMean s
        (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖^2) :=
    finiteMean_nonneg s _ (fun i _ => sq_nonneg _)
  exact hp.trans
    (Real.rpow_le_rpow h0 hm (by positivity))

theorem affine_omitted_products_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ι → ℂ)
    (c d : ℝ) (u : ℂ)
    (hs : 0 < s.card)
    (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) =
      ((s.card:ℝ):ℂ)*u) :
    (∑ i ∈ s,
      ∏ j ∈ s.erase i, ‖(c:ℂ)+(d:ℂ)*q j‖) ≤
      (s.card:ℝ) *
      (c^2+2*c*d*u.re+d^2)^(((s.card:ℝ)-1)/2) := by
  have hp :=
    omitted_products_le_square_mean s
      (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖) hs
      (fun i _ => norm_nonneg _)
  have hm :=
    affine_square_mean_le s q c d u hs hq hsum
  have h0 :
      0 ≤ finiteMean s
        (fun i => ‖(c:ℂ)+(d:ℂ)*q i‖^2) :=
    finiteMean_nonneg s _ (fun i _ => sq_nonneg _)
  have hcard1 : (1:ℝ) ≤ (s.card:ℝ) := by
    exact_mod_cast (show 1 ≤ s.card by omega)
  exact hp.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h0 hm
        (by linarith only [hcard1]))
      (by positivity))

/-! ## Calculus of finite products of complex-valued functions -/

theorem complex_real_cast_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := by
  have h : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  simpa using h.ofReal_comp

/-! ## The two segment products -/

def polarSegment {ι : Type*}
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, ((a:ℂ)+((polarA a*t:ℝ):ℂ)*q i)

def originFactor (a : ℝ) (q : ℂ) (t : ℝ) : ℂ :=
  1-(a:ℂ)*(t:ℂ)*q

def originSegment {ι : Type*}
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, originFactor a (q i) t

def originOmit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (i : ι) (t : ℝ) : ℂ :=
  ∏ j ∈ s.erase i, originFactor a (q j) t

def originRemainder {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)*(∑ i ∈ s, (q i)^2*originOmit s a q i t)

theorem origin_factor_affine (a : ℝ) (q : ℂ) (t : ℝ) :
    originFactor a q t = (1:ℂ)+((-a*t:ℝ):ℂ)*q := by
  unfold originFactor
  push_cast
  ring

theorem origin_factor_deriv (a : ℝ) (q : ℂ) (t : ℝ) :
    HasDerivAt (originFactor a q) (-(a:ℂ)*q) t := by
  have h := (((complex_real_cast_deriv t).const_mul (a:ℂ)).mul_const q).const_sub (1:ℂ)
  unfold originFactor
  simpa only [mul_one, neg_mul] using h

theorem origin_factor_continuous (a : ℝ) (q : ℂ) :
    Continuous (originFactor a q) := by
  have h : Differentiable ℝ (originFactor a q) :=
    fun t => (origin_factor_deriv a q t).differentiableAt
  exact h.continuous

theorem polar_segment_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    Continuous (polarSegment s a q) := by
  have hd : Continuous (fun t : ℝ => polarA a*t) :=
    continuous_const.mul continuous_id
  have hf (i : ι) : Continuous (fun t : ℝ =>
      (a:ℂ)+((polarA a*t:ℝ):ℂ)*q i) :=
    continuous_const.add ((Complex.continuous_ofReal.comp hd).mul continuous_const)
  exact continuous_finsetProd (f := fun i t => (a:ℂ)+((polarA a*t:ℝ):ℂ)*q i) s
    (fun i _ => hf i)

theorem origin_segment_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    Continuous (originSegment s a q) :=
  continuous_finsetProd (f := fun i => originFactor a (q i)) s
    (fun i _ => origin_factor_continuous a (q i))

private theorem origin_omit_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (i : ι) :
    Continuous (originOmit s a q i) :=
  continuous_finsetProd (f := fun j => originFactor a (q j)) (s.erase i)
    (fun j _ => origin_factor_continuous a (q j))

theorem origin_remainder_continuous {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    Continuous (originRemainder s a q) := by
  have hsum : Continuous (fun t : ℝ =>
      ∑ i ∈ s, (q i)^2*originOmit s a q i t) :=
    continuous_finsetSum (f := fun i t => (q i)^2*originOmit s a q i t) s
      (fun i _ => continuous_const.mul (origin_omit_continuous s a q i))
  exact Complex.continuous_ofReal.mul hsum

/-! ## Deriving the polar inequality -/

private theorem unit_norm_square_le (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z‖^2 ≤ 1 := by
  have h := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ 1+‖z‖ by positivity)
  nlinarith only [h]

theorem polar_ratio_norm_ge_one (a : ℝ) (z : ℂ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ‖z‖ ≤ 1) (hza : (a:ℂ)-z ≠ 0) :
    1 ≤ ‖((1:ℂ)-(a:ℂ)*z)/((a:ℂ)-z)‖ := by
  have he :
      ‖(1:ℂ)-(a:ℂ)*z‖^2-‖(a:ℂ)-z‖^2 =
        (1-a^2)*(1-‖z‖^2) := by
    rw [norm_sq_components ((1:ℂ)-(a:ℂ)*z),
      norm_sq_components ((a:ℂ)-z), norm_sq_components z]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have hA : 0 ≤ 1-a^2 := (polarA_pos a ha0 ha1).le
  have hp := mul_nonneg hA (sub_nonneg.mpr (unit_norm_square_le z hz))
  have hle : ‖(a:ℂ)-z‖ ≤ ‖(1:ℂ)-(a:ℂ)*z‖ := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h)
      (show 0 < ‖(a:ℂ)-z‖+‖(1:ℂ)-(a:ℂ)*z‖ by
        linarith only [h, norm_nonneg ((1:ℂ)-(a:ℂ)*z)])
    nlinarith only [he, hp, hh]
  have hd : 0 < ‖(a:ℂ)-z‖ := norm_pos_iff.mpr hza
  rw [Complex.norm_div]
  apply (le_div_iff₀ hd).2
  simpa only [one_mul] using hle

theorem polar_segment_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a t : ℝ) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u) :
    ‖polarSegment s a q t‖ ≤ (polarQ a u.re t)^((s.card:ℝ)/2) := by
  have h := affine_product_norm_le s q a (polarA a*t) u hs hq hsum
  have he : a^2+2*a*(polarA a*t)*u.re+(polarA a*t)^2 = polarQ a u.re t := by
    unfold polarQ
    ring
  rw [he] at h
  exact h

theorem polar_integral_bound_from_identity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hza : ∀ i ∈ s, (a:ℂ)-z i ≠ 0)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u)
    (hid : (∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))) =
      ∫ t in (0:ℝ)..1, polarSegment s a q t) :
    1 ≤ polarIntegral (s.card:ℝ) a u.re := by
  have hp : 1 ≤ ‖∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))‖ := by
    rw [Complex.norm_prod]
    exact Finset.one_le_prod
      (fun i hi => polar_ratio_norm_ge_one a (z i) ha0 ha1 (hz i hi) (hza i hi))
  have hf := (polar_segment_continuous s a q).norm
  have hquad : Continuous (polarQ a u.re) := by
    unfold polarQ
    fun_prop
  have hg : Continuous (fun t : ℝ => (polarQ a u.re t)^((s.card:ℝ)/2)) :=
    (Real.continuous_rpow_const (show 0 ≤ (s.card:ℝ)/2 by positivity)).comp hquad
  unfold polarIntegral
  calc
    (1:ℝ) ≤ ‖∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))‖ := hp
    _ = ‖∫ t in (0:ℝ)..1, polarSegment s a q t‖ := congrArg norm hid
    _ ≤ ∫ t in (0:ℝ)..1, ‖polarSegment s a q t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
      (fun t _ => polar_segment_norm_le s a t q u hs hq hsum)

/-! ## The differentiated origin product -/

private theorem origin_segment_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (i : ι) (hi : i ∈ s) (t : ℝ) :
    originSegment s a q t = originFactor a (q i) t*originOmit s a q i t := by
  unfold originSegment originOmit
  exact (Finset.mul_prod_erase s (fun j => originFactor a (q j) t) hi).symm

private theorem origin_sum_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) :
    (∑ i ∈ s, q i*originOmit s a q i t) =
      (∑ i ∈ s, q i)*originSegment s a q t +
        (a:ℂ)*(t:ℂ)*(∑ i ∈ s, (q i)^2*originOmit s a q i t) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [origin_segment_split s a q i hi t]
  unfold originFactor
  ring

theorem origin_segment_deriv {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (t : ℝ) :
    HasDerivAt (originSegment s a q)
      (-((a:ℂ)*(∑ i ∈ s, q i))*originSegment s a q t -
        (a:ℂ)^2*originRemainder s a q t) t := by
  have h := HasDerivAt.fun_finsetProd (u := s) (f := fun i => originFactor a (q i))
    (f' := fun i => -(a:ℂ)*q i) (fun i _ => origin_factor_deriv a (q i) t)
  simp only [smul_eq_mul, mul_comm _ (-(a:ℂ)*_)] at h
  change HasDerivAt (originSegment s a q)
    (∑ i ∈ s, (-(a:ℂ)*q i)*originOmit s a q i t) t at h
  have he :
      (∑ i ∈ s, (-(a:ℂ)*q i)*originOmit s a q i t) =
      -((a:ℂ)*(∑ i ∈ s, q i))*originSegment s a q t -
        (a:ℂ)^2*originRemainder s a q t := by
    calc
      _ = -(a:ℂ)*(∑ i ∈ s, q i*originOmit s a q i t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [origin_sum_split]
        unfold originRemainder
        ring
  rw [he] at h
  exact h

/-- The integrated derivative identity, without division by any factor of F. -/
theorem origin_integrated_derivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) :
    (1:ℂ) = originSegment s a q 1 +
      (a:ℂ)*(∑ i ∈ s, q i)*(∫ t in (0:ℝ)..1, originSegment s a q t) +
      (a:ℂ)^2*(∫ t in (0:ℝ)..1, originRemainder s a q t) := by
  let F : ℝ → ℂ := originSegment s a q
  let R : ℝ → ℂ := originRemainder s a q
  let c : ℂ := (a:ℂ)*(∑ i ∈ s, q i)
  have h1 : Continuous (fun t : ℝ => (-c)*F t) :=
    continuous_const.mul (origin_segment_continuous s a q)
  have h2 : Continuous (fun t : ℝ => (a:ℂ)^2*R t) :=
    continuous_const.mul (origin_remainder_continuous s a q)
  have hi : (∫ t in (0:ℝ)..1, ((-c)*F t-(a:ℂ)^2*R t)) = F 1-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => origin_segment_deriv s a q t)
      ((h1.sub h2).intervalIntegrable 0 1)
  have hF0 : F 0 = 1 := by simp [F, originSegment, originFactor]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hF0] at hi
  change (1:ℂ) = F 1+c*(∫ t in (0:ℝ)..1, F t)+(a:ℂ)^2*(∫ t in (0:ℝ)..1, R t)
  calc
    (1:ℂ) = F 1-(F 1-1) := by ring
    _ = _ := by rw [← hi]; ring

/-! ## The integral norm of the remainder -/

theorem origin_remainder_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a t : ℝ) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (ht : 0 ≤ t) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u) :
    ‖originRemainder s a q t‖ ≤
      (s.card:ℝ)*(t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) := by
  have hO : (∑ i ∈ s, ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖) ≤
      (s.card:ℝ)*(originBeta a u.re t)^(((s.card:ℝ)-1)/2) := by
    have h := affine_omitted_products_le s q 1 (-a*t) u hs hq hsum
    have he : (1:ℝ)^2+2*1*(-a*t)*u.re+(-a*t)^2 = originBeta a u.re t := by
      unfold originBeta
      ring
    rw [he] at h
    simpa [origin_factor_affine] using h
  have hS : ‖∑ i ∈ s, (q i)^2*originOmit s a q i t‖ ≤
      ∑ i ∈ s, ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖ := by
    refine (norm_sum_le s (fun i => (q i)^2*originOmit s a q i t)).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    rw [Complex.norm_mul, Complex.norm_pow]
    unfold originOmit
    rw [Complex.norm_prod]
    have hn : 0 ≤ ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖ :=
      Finset.prod_nonneg (fun j _ => norm_nonneg _)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (unit_norm_square_le (q i) (hq i hi)) hn
  unfold originRemainder
  rw [Complex.norm_mul, Complex.norm_of_nonneg ht]
  calc
    _ ≤ t*(∑ i ∈ s, ∏ j ∈ s.erase i, ‖originFactor a (q j) t‖) :=
      mul_le_mul_of_nonneg_left hS ht
    _ ≤ t*((s.card:ℝ)*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
      mul_le_mul_of_nonneg_left hO ht
    _ = _ := by ring

theorem origin_remainder_integral_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (q : ι → ℂ) (u : ℂ)
    (hs : 0 < s.card) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u) :
    ‖∫ t in (0:ℝ)..1, originRemainder s a q t‖ ≤
      (s.card:ℝ)*(∫ t in (0:ℝ)..1,
        t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) := by
  have hc1 : (1:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast (show 1 ≤ s.card by omega)
  have hpow0 : 0 ≤ ((s.card:ℝ)-1)/2 := by linarith only [hc1]
  have hβ : Continuous (originBeta a u.re) := by
    unfold originBeta
    fun_prop
  have hp : Continuous (fun t : ℝ => (originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
    (Real.continuous_rpow_const hpow0).comp hβ
  have hg : Continuous (fun t : ℝ => t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
    continuous_id.mul hp
  have hG : Continuous (fun t : ℝ =>
      (s.card:ℝ)*(t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2))) :=
    continuous_const.mul hg
  have hf := (origin_remainder_continuous s a q).norm
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖originRemainder s a q t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0:ℝ)..1, (s.card:ℝ)*(t*(originBeta a u.re t)^(((s.card:ℝ)-1)/2)) :=
      intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
        (hf.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)
        (fun t ht => origin_remainder_norm_le s a t q u hs ht.1 hq hsum)
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-! ## The four algebraic identities and their contradiction -/

/-- Exactly the identities that must be supplied by the polynomial factorization.
The omitted-root cofactors do not divide by a possibly zero root. -/
structure PolarOriginIdentities {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ) : Prop where
  polar_eq :
    (∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))) =
      ∫ t in (0:ℝ)..1, polarSegment s a q t
  origin_eq :
    (∫ t in (0:ℝ)..1, originSegment s a q t) =
      ((-1:ℂ)^s.card/(((s.card:ℝ):ℂ)+1))*joinedProd s z q
  endpoint_eq :
    originSegment s a q 1 =
      ((-1:ℂ)^s.card/(((s.card:ℝ):ℂ)+1))*
        (joinedProd s z q+(a:ℂ)*(∑ i ∈ s, rootCofactor s z q i))
  centroid_eq :
    (∑ i ∈ s, (1:ℂ)/(starRingEnd ℂ (q i))) +
      (((s.card:ℝ):ℂ)/(((s.card:ℝ):ℂ)+1))*
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*((s.card:ℝ):ℂ)^2/(((s.card:ℝ):ℂ)+1)

def segmentMean {ι : Type*} (s : Finset ι) (q : ι → ℂ) : ℂ :=
  (∑ i ∈ s, q i)/((s.card:ℝ):ℂ)

theorem segment_mean_spec {ι : Type*} (s : Finset ι) (q : ι → ℂ)
    (hs : 0 < s.card) :
    (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*segmentMean s q := by
  have hr : (0:ℝ) < (s.card:ℝ) := by exact_mod_cast hs
  have hc : ((s.card:ℝ):ℂ) ≠ 0 := by
    intro h
    have h' : (s.card:ℝ) = 0 := by simpa using congrArg Complex.re h
    linarith only [hr, h']
  unfold segmentMean
  field_simp [hc]

theorem origin_inequality_from_identities {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ) (u : ℂ)
    (hm5 : 5 ≤ s.card) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0)
    (hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u)
    (hid : PolarOriginIdentities s a z q) :
    (s.card:ℝ)*polarA a+a*u.re ≤
      (1-u.re^2)/(2*(s.card:ℝ))+originMoment (s.card:ℝ) a u.re := by
  let m : ℝ := (s.card:ℝ)
  let I : ℂ := ∫ t in (0:ℝ)..1, originSegment s a q t
  let R : ℂ := ∫ t in (0:ℝ)..1, originRemainder s a q t
  let B : ℝ := ∫ t in (0:ℝ)..1, t*(originBeta a u.re t)^((m-1)/2)
  let L : ℝ := 1+m*a^2-a*u.re+(1-u.re^2)/(2*m)
  have hs : 0 < s.card := by omega
  have hm : 5 ≤ m := by
    change (5:ℝ) ≤ (s.card:ℝ)
    exact_mod_cast hm5
  have hn : 0 < m+1 := by linarith only [hm]
  have hu := mean_q_norm_le_one s q u hs hq hsum
  have hτ : ‖(-1:ℂ)^s.card‖ = 1 := by rw [Complex.norm_pow]; simp
  have hL :
      ‖originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I‖ ≤ L/(m+1) :=
    origin_linear_bound_from_identities s m a z q u ((-1:ℂ)^s.card)
      I (originSegment s a q 1) hm ha0 ha1 hz hq hq0 hu hτ hsum
      hid.centroid_eq hid.origin_eq hid.endpoint_eq
  have hR : ‖R‖ ≤ m*B := origin_remainder_integral_norm_le s a q u hs hq hsum
  have hidentity :
      (1:ℂ) = (originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I)+(a:ℂ)^2*R := by
    have h := origin_integrated_derivative s a q
    rw [hsum] at h
    change (1:ℂ) = originSegment s a q 1+(a:ℂ)*((m:ℂ)*u)*I+(a:ℂ)^2*R at h
    calc
      (1:ℂ) = originSegment s a q 1+(a:ℂ)*((m:ℂ)*u)*I+(a:ℂ)^2*R := h
      _ = _ := by ring
  have hnorm : (1:ℝ) ≤
      ‖originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I‖+a^2*‖R‖ := by
    calc
      (1:ℝ) = ‖(1:ℂ)‖ := by simp
      _ = ‖(originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I)+(a:ℂ)^2*R‖ :=
        congrArg norm hidentity
      _ ≤ ‖originSegment s a q 1+(a:ℂ)*(m:ℂ)*u*I‖+‖(a:ℂ)^2*R‖ :=
        norm_add_le _ _
      _ = _ := by rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_of_nonneg ha0.le]
  have hmain : (1:ℝ) ≤ L/(m+1)+a^2*(m*B) :=
    hnorm.trans (add_le_add hL (mul_le_mul_of_nonneg_left hR (sq_nonneg a)))
  have hmul := mul_le_mul_of_nonneg_left hmain hn.le
  have hcancel : (m+1)*(L/(m+1)) = L := by field_simp [ne_of_gt hn]
  rw [mul_one, mul_add, hcancel] at hmul
  change m*(1-a^2)+a*u.re ≤ (1-u.re^2)/(2*m)+a^2*(m*(m+1))*B
  dsimp only [L] at hmul
  nlinarith only [hmul]

/-- The polynomial reduction: the root bounds and the four identities are
incompatible in every positive cardinality. -/
theorem finite_polar_origin_contradiction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z q : ι → ℂ)
    (hs : 0 < s.card) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hq : ∀ i ∈ s, ‖q i‖ ≤ 1)
    (hq0 : ∀ i ∈ s, q i ≠ 0) (hza : ∀ i ∈ s, (a:ℂ)-z i ≠ 0)
    (hid : PolarOriginIdentities s a z q) : False := by
  let u : ℂ := segmentMean s q
  have hsum : (∑ i ∈ s, q i) = ((s.card:ℝ):ℂ)*u := segment_mean_spec s q hs
  have hu := mean_q_norm_le_one s q u hs hq hsum
  have hx : -1 ≤ u.re ∧ u.re ≤ 1 :=
    abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hp := polar_integral_bound_from_identity s a z q u hs ha0 ha1 hz hq hza hsum hid.polar_eq
  have hm5 : 5 ≤ s.card := by
    by_contra! h
    exact (not_lt_of_ge hp)
      (polar_small_degree_lt_one s.card a u.re (by omega) (by omega) ha0 ha1 hx.1 hx.2)
  have ho := origin_inequality_from_identities s a z q u hm5 ha0 ha1 hz hq hq0 hsum hid
  exact analytical_polar_origin_incompatibility s.card a u.re
    (by omega) ha0 ha1 hx.1 hx.2 hp ho

open Polynomial ComplexConjugate

/-! ## Cardinalities and polynomial products -/

def rootCountC {ι : Type*} (s : Finset ι) : ℂ :=
  ((s.card:ℝ):ℂ)

def rootDegreeC {ι : Type*} (s : Finset ι) : ℂ :=
  rootCountC s+1

theorem rootCountC_eq_natCast {ι : Type*}
    (s : Finset ι) :
    rootCountC s = (s.card:ℂ) := by
  unfold rootCountC
  push_cast
  rfl

theorem rootDegreeC_norm {ι : Type*} (s : Finset ι) :
    ‖rootDegreeC s‖ = (s.card : ℝ) + 1 := by
  have hn : (0 : ℝ) ≤ (s.card : ℝ) + 1 := by
    positivity
  have hc : rootDegreeC s =
      (((s.card : ℝ) + 1 : ℝ) : ℂ) := by
    simp only [rootDegreeC, rootCountC]
    push_cast
    ring
  rw [hc, Complex.norm_of_nonneg hn]

theorem rootDegreeC_ne_zero {ι : Type*}
    (s : Finset ι) :
    rootDegreeC s ≠ 0 := by
  intro h
  have hn := rootDegreeC_norm s
  rw [h, norm_zero] at hn
  have hp : (0:ℝ) < (s.card:ℝ)+1 := by positivity
  linarith only [hn, hp]

def rootPolynomial {ι : Type*}
    (s : Finset ι) (z : ι → ℂ) : Polynomial ℂ :=
  ∏ i ∈ s, (X-C (z i))

def rootedPolynomial {ι : Type*}
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) :
    Polynomial ℂ :=
  (X-C A)*rootPolynomial s z

abbrev DerivativeFactorization {ι : Type*}
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ) : Prop :=
  (rootedPolynomial s A z).derivative =
    C (rootDegreeC s)*rootPolynomial s w

theorem rootPolynomial_monic {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).Monic := monic_prod_X_sub_C z s

theorem rootPolynomial_natDegree
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).natDegree = s.card := by
  unfold rootPolynomial
  rw [natDegree_prod_of_monic s _ (fun i _ => monic_X_sub_C (z i))]
  simp

theorem rootedPolynomial_natDegree
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) :
    (rootedPolynomial s A z).natDegree = s.card+1 := by
  unfold rootedPolynomial
  rw [Polynomial.natDegree_mul
    (Polynomial.monic_X_sub_C A).ne_zero
    (rootPolynomial_monic s z).ne_zero,
    Polynomial.natDegree_X_sub_C,
    rootPolynomial_natDegree]
  omega

theorem rootPolynomial_nextCoeff
    {ι : Type*}
    (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).nextCoeff =
      -(∑ i ∈ s, z i) := by
  exact prod_X_sub_C_nextCoeff z

theorem rootedPolynomial_nextCoeff
    {ι : Type*}
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) :
    (rootedPolynomial s A z).nextCoeff =
      -(A+∑ i ∈ s, z i) := by
  unfold rootedPolynomial
  rw [(Polynomial.monic_X_sub_C A).nextCoeff_mul
      (rootPolynomial_monic s z),
    Polynomial.nextCoeff_X_sub_C,
    rootPolynomial_nextCoeff]
  ring

theorem rootPolynomial_eval
    {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) (x : ℂ) :
    (rootPolynomial s z).eval x =
      ∏ i ∈ s, (x-z i) := by
  unfold rootPolynomial
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

theorem rootedPolynomial_eval
    {ι : Type*} (s : Finset ι)
    (A : ℂ) (z : ι → ℂ) (x : ℂ) :
    (rootedPolynomial s A z).eval x =
      (x-A)*(∏ i ∈ s, (x-z i)) := by
  simp only [rootedPolynomial, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, rootPolynomial_eval]

theorem rootPolynomial_derivative
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) :
    (rootPolynomial s z).derivative =
      ∑ i ∈ s, rootPolynomial (s.erase i) z := by
  simp only [rootPolynomial, derivative_prod_finset, derivative_X_sub_C, mul_one]

theorem rootPolynomial_derivative_eval
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (x : ℂ) :
    (rootPolynomial s z).derivative.eval x =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (x-z j) := by
  rw [rootPolynomial_derivative]
  change (Polynomial.evalRingHom x)
    (∑ i ∈ s, rootPolynomial (s.erase i) z) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact rootPolynomial_eval (s.erase i) z x

theorem rootedPolynomial_derivative_eval
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z : ι → ℂ) (x : ℂ) :
    (rootedPolynomial s A z).derivative.eval x =
      (∏ i ∈ s, (x-z i)) +
        (x-A)*(∑ i ∈ s,
          ∏ j ∈ s.erase i, (x-z j)) := by
  simp only [rootedPolynomial,
    Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, rootPolynomial_eval,
    rootPolynomial_derivative_eval]

/-! ## Integration along a complex segment -/

theorem polynomial_segment_integral
    (P : Polynomial ℂ) (A b : ℂ) :
    P.eval b-P.eval A =
      (b-A)*(∫ t in (0:ℝ)..1,
        P.derivative.eval (A+(t:ℂ)*(b-A))) := by
  let H : Polynomial ℂ := C A+C (b-A)*X
  let G : Polynomial ℂ := P.comp H
  have hHe (t : ℂ) :
      H.eval t = A+t*(b-A) := by
    simp [H, Polynomial.eval_add, Polynomial.eval_mul]
    ring
  have hHd : H.derivative = C (b-A) := by
    unfold H
    rw [derivative_add, derivative_C, zero_add, derivative_C_mul_X]
  have hGe (t : ℂ) :
      G.eval t = P.eval (A+t*(b-A)) := by
    dsimp only [G]
    rw [Polynomial.eval_comp, hHe]
  have hGd (t : ℂ) :
      G.derivative.eval t =
        (b-A)*P.derivative.eval (A+t*(b-A)) := by
    dsimp only [G]
    rw [Polynomial.derivative_comp, hHd,
      Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hHe]
  have hcD : Differentiable ℂ
      (fun x : ℂ => G.derivative.eval x) :=
    fun x =>
      (Polynomial.hasDerivAt G.derivative x).differentiableAt
  have hc : Continuous
      (fun t : ℝ => G.derivative.eval (t:ℂ)) :=
    hcD.continuous.comp Complex.continuous_ofReal
  have hi :
      (∫ t in (0:ℝ)..1, G.derivative.eval (t:ℂ)) =
        G.eval ((1:ℝ):ℂ)-G.eval ((0:ℝ):ℂ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (G.hasDerivAt (t:ℂ)).comp_ofReal)
      (hc.intervalIntegrable 0 1)
  have he :
      (fun t : ℝ => G.derivative.eval (t:ℂ)) =
      (fun t : ℝ =>
        (b-A)*P.derivative.eval
          (A+(t:ℂ)*(b-A))) :=
    funext (fun t => hGd (t:ℂ))
  rw [he, intervalIntegral.integral_const_mul,
    hGe, hGe] at hi
  have h1 : A+((1:ℝ):ℂ)*(b-A) = b := by
    push_cast
    ring
  have h0 : A+((0:ℝ):ℂ)*(b-A) = A := by simp
  rw [h1, h0] at hi
  exact hi.symm

/-! ## Reciprocal critical points and normalized products -/

def reciprocalCritical {ι : Type*}
    (A : ℂ) (w : ι → ℂ) (i : ι) : ℂ :=
  (A-w i)⁻¹

def normalizedSegment {ι : Type*}
    (s : Finset ι) (A b : ℂ)
    (q : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, ((1:ℂ)+(t:ℂ)*(b-A)*q i)

theorem weighted_derivative_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0)
    (x : ℂ) :
    (rootedPolynomial s A z).derivative.eval x *
      (∏ i ∈ s, reciprocalCritical A w i) =
    rootDegreeC s *
      (∏ i ∈ s,
        ((1:ℂ)+(x-A)*reciprocalCritical A w i)) := by
  rw [hd, Polynomial.eval_mul,
    Polynomial.eval_C, rootPolynomial_eval]
  calc
    _ = rootDegreeC s *
        (∏ i ∈ s, (x-w i)*reciprocalCritical A w i) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      unfold reciprocalCritical
      field_simp [haw i hi]
      ring

theorem weighted_product_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0) :
    (∏ i ∈ s, (A-z i)) *
      (∏ i ∈ s, reciprocalCritical A w i) =
      rootDegreeC s := by
  have h := weighted_derivative_identity s A z w hd haw A
  rw [rootedPolynomial_derivative_eval] at h
  simpa using h

theorem other_root_differences_ne_zero
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0) :
    ∀ i ∈ s, A-z i ≠ 0 := by
  intro i hi hz
  have h := weighted_product_identity s A z w hd haw
  rw [← Finset.mul_prod_erase s
    (fun j => A-z j) hi] at h
  simp only [hz, zero_mul] at h
  exact rootDegreeC_ne_zero s h.symm

theorem weighted_segment_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s A z w)
    (haw : ∀ i ∈ s, A-w i ≠ 0)
    (b : ℂ) :
    (rootedPolynomial s A z).eval b *
      (∏ i ∈ s, reciprocalCritical A w i) =
    (b-A)*rootDegreeC s *
      (∫ t in (0:ℝ)..1,
        normalizedSegment s A b
          (reciprocalCritical A w) t) := by
  let P : Polynomial ℂ := rootedPolynomial s A z
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  have hroot : P.eval A = 0 := by
    simp [P, rootedPolynomial_eval]
  have h := polynomial_segment_integral P A b
  rw [hroot, sub_zero] at h
  change P.eval b*Q =
    (b-A)*rootDegreeC s *
      (∫ t in (0:ℝ)..1,
        normalizedSegment s A b q t)
  calc
    _ = (b-A)*(Q*(∫ t in (0:ℝ)..1,
        P.derivative.eval (A+(t:ℂ)*(b-A)))) := by
      rw [h]
      ring
    _ = (b-A)*(∫ t in (0:ℝ)..1,
        Q*P.derivative.eval (A+(t:ℂ)*(b-A))) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (b-A)*(∫ t in (0:ℝ)..1,
        rootDegreeC s*normalizedSegment s A b q t) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      calc
        _ = P.derivative.eval (A+(t:ℂ)*(b-A))*Q := by
          ring
        _ = rootDegreeC s *
            (∏ i ∈ s, ((1:ℂ)+
              (A+(t:ℂ)*(b-A)-A)*q i)) :=
          weighted_derivative_identity s A z w hd haw _
        _ = _ := by
          unfold normalizedSegment
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      ring

/-! ## The centroid identity from the coefficients -/

theorem rooted_derivative_centroid
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ℂ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (hd : DerivativeFactorization s A z w) :
    rootCountC s*(A+∑ i ∈ s, z i) =
      rootDegreeC s*(∑ i ∈ s, w i) := by
  have hpdeg : 0 < (rootedPolynomial s A z).natDegree := by
    rw [rootedPolynomial_natDegree]
    omega
  have hwdeg : 0 < (rootPolynomial s w).natDegree := by
    rw [rootPolynomial_natDegree]
    exact hs
  have hp := rootedPolynomial_nextCoeff s A z
  rw [Polynomial.nextCoeff_of_natDegree_pos hpdeg,
    rootedPolynomial_natDegree] at hp
  have hp' :
      (rootedPolynomial s A z).coeff s.card =
        -(A+∑ i ∈ s, z i) := by
    simpa using hp
  have hw := rootPolynomial_nextCoeff s w
  rw [Polynomial.nextCoeff_of_natDegree_pos hwdeg,
    rootPolynomial_natDegree] at hw
  have hk : s.card-1+1 = s.card := by omega
  have hcast :
      ((s.card-1:ℕ):ℂ)+1 = (s.card:ℂ) := by
    calc
      _ = ((s.card-1+1:ℕ):ℂ) := by
        push_cast
        rfl
      _ = _ := by rw [hk]
  have h :
      (rootedPolynomial s A z).derivative.coeff (s.card - 1) =
        (C (rootDegreeC s) * rootPolynomial s w).coeff
          (s.card - 1) := by
    exact congrArg
      (fun p : Polynomial ℂ => p.coeff (s.card - 1)) hd
  rw [Polynomial.coeff_derivative, hk, hp',
    Polynomial.coeff_C_mul, hw, hcast] at h
  rw [rootCountC_eq_natCast]
  linear_combination -h

theorem centroid_reciprocal_identity
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (hd : DerivativeFactorization s (a:ℂ) z w) :
    (∑ i ∈ s, (1:ℂ)/
      (starRingEnd ℂ (reciprocalCritical (a:ℂ) w i))) +
      (rootCountC s/rootDegreeC s) *
        (∑ i ∈ s, starRingEnd ℂ (z i)) =
      (a:ℂ)*(rootCountC s)^2/rootDegreeC s := by
  let m : ℂ := rootCountC s
  let n : ℂ := rootDegreeC s
  let Z : ℂ := ∑ i ∈ s, starRingEnd ℂ (z i)
  let W : ℂ := ∑ i ∈ s, starRingEnd ℂ (w i)
  have hn : n ≠ 0 := rootDegreeC_ne_zero s
  have hc : m*((a:ℂ)+Z) = n*W := by
    have hh := congrArg
      (fun x : ℂ => starRingEnd ℂ x)
      (rooted_derivative_centroid s (a:ℂ) z w hs hd)
    simpa [m, n, Z, W, rootCountC, rootDegreeC,
      map_add, map_mul, map_sum] using hh
  have hsum :
      (∑ i ∈ s, (1:ℂ)/
        (starRingEnd ℂ (reciprocalCritical (a:ℂ) w i))) =
      m*(a:ℂ)-W := by
    calc
      _ = ∑ i ∈ s, ((a:ℂ)-starRingEnd ℂ (w i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [reciprocalCritical, one_div, map_inv₀, inv_inv, map_sub, Complex.conj_ofReal]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const]
        simp [m, W, rootCountC_eq_natCast, nsmul_eq_mul]
  change (∑ i ∈ s, (1:ℂ)/
      (starRingEnd ℂ (reciprocalCritical (a:ℂ) w i))) +
      (m/n)*Z = (a:ℂ)*m^2/n
  rw [hsum]
  apply mul_right_cancel₀ hn
  calc
    _ = n*(m*(a:ℂ)-W)+m*Z := by
      field_simp [hn]
    _ = n*m*(a:ℂ)-n*W+m*Z := by ring
    _ = n*m*(a:ℂ)-m*((a:ℂ)+Z)+m*Z := by
      rw [← hc]
    _ = (a:ℂ)*m^2 := by
      dsimp only [m, n, rootDegreeC]
      ring
    _ = _ := by field_simp [hn]

/-! ## The two origin identities -/

theorem origin_integral_from_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (ha0 : 0 < a)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    (∫ t in (0:ℝ)..1,
      originSegment s a (reciprocalCritical (a:ℂ) w) t) =
    ((-1:ℂ)^s.card/rootDegreeC s)*
      joinedProd s z (reciprocalCritical (a:ℂ) w) := by
  let A : ℂ := (a:ℂ)
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  let τ : ℂ := (-1:ℂ)^s.card
  let I : ℂ := ∫ t in (0:ℝ)..1, originSegment s a q t
  have haC : A ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ha0.ne'
  have hn := rootDegreeC_ne_zero s
  have hseg :
      normalizedSegment s A 0 q = originSegment s a q := by
    funext t
    unfold normalizedSegment originSegment originFactor
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [A]
    ring
  have h := weighted_segment_identity s A z w hd haw 0
  change (rootedPolynomial s A z).eval 0*Q =
      (0-A)*rootDegreeC s *
        (∫ t in (0:ℝ)..1, normalizedSegment s A 0 q t) at h
  rw [hseg] at h
  have hp :
      (rootedPolynomial s A z).eval 0*Q =
        (-A)*τ*joinedProd s z q := by
    rw [rootedPolynomial_eval]
    simp only [zero_sub, Finset.prod_neg z]
    unfold joinedProd
    dsimp only [Q, τ]
    ring
  rw [hp, zero_sub] at h
  have hcancel : τ*joinedProd s z q = rootDegreeC s*I :=
    mul_left_cancel₀ (neg_ne_zero.mpr haC)
      (by simpa only [mul_assoc] using h)
  change I = (τ/rootDegreeC s)*joinedProd s z q
  calc
    _ = (rootDegreeC s*I)/rootDegreeC s := by
      field_simp [hn]
    _ = _ := by rw [← hcancel]; ring

theorem origin_endpoint_from_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    originSegment s a (reciprocalCritical (a:ℂ) w) 1 =
      ((-1:ℂ)^s.card/rootDegreeC s)*
        (joinedProd s z (reciprocalCritical (a:ℂ) w) +
          (a:ℂ)*(∑ i ∈ s,
            rootCofactor s z (reciprocalCritical (a:ℂ) w) i)) := by
  let A : ℂ := (a:ℂ)
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  let Z : ℂ := ∏ i ∈ s, z i
  let S : ℂ := ∑ i ∈ s, ∏ j ∈ s.erase i, z j
  let τ : ℂ := (-1:ℂ)^s.card
  have hn := rootDegreeC_ne_zero s
  have hneg (i : ι) (hi : i ∈ s) :
      (-A)*(∏ j ∈ s.erase i, -z j) =
        τ*A*(∏ j ∈ s.erase i, z j) := by
    have hsign :
        (-1:ℂ)*(-1:ℂ)^(s.erase i).card = τ := by
      simpa only [Finset.prod_const, τ] using
        Finset.mul_prod_erase s (fun _ => (-1:ℂ)) hi
    rw [Finset.prod_neg]
    calc
      _ = ((-1:ℂ)*(-1:ℂ)^(s.erase i).card) *
          A*(∏ j ∈ s.erase i, z j) := by ring
      _ = _ := by rw [hsign]
  have hsum :
      (-A)*(∑ i ∈ s, ∏ j ∈ s.erase i, -z j) =
        τ*A*S := by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact hneg i hi
  have hp :
      (rootedPolynomial s A z).derivative.eval 0 =
        τ*(Z+A*S) := by
    rw [rootedPolynomial_derivative_eval]
    simp only [zero_sub]
    rw [Finset.prod_neg z, hsum]
    change τ*Z+τ*A*S = τ*(Z+A*S)
    ring
  have hSQ :
      S*Q = ∑ i ∈ s, rootCofactor s z q i := by
    dsimp only [S, Q, rootCofactor]
    rw [Finset.sum_mul]
  have hF :
      (∏ i ∈ s, ((1:ℂ)+(0-A)*q i)) =
        originSegment s a q 1 := by
    unfold originSegment originFactor
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [A]
    push_cast
    ring
  have h := weighted_derivative_identity s A z w hd haw 0
  change (rootedPolynomial s A z).derivative.eval 0*Q =
    rootDegreeC s*(∏ i ∈ s, ((1:ℂ)+(0-A)*q i)) at h
  rw [hp, hF] at h
  have he :
      rootDegreeC s*originSegment s a q 1 =
        τ*(joinedProd s z q+
          A*(∑ i ∈ s, rootCofactor s z q i)) := by
    calc
      _ = τ*(Z+A*S)*Q := h.symm
      _ = τ*(Z*Q+A*(S*Q)) := by ring
      _ = _ := by rw [hSQ]; rfl
  change originSegment s a q 1 =
    (τ/rootDegreeC s)*
      (joinedProd s z q+A*(∑ i ∈ s, rootCofactor s z q i))
  calc
    _ = (rootDegreeC s*originSegment s a q 1)/
        rootDegreeC s := by
      field_simp [hn]
    _ = _ := by rw [he]; ring

/-! ## The polar identity -/

theorem polar_integral_from_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    (∏ i ∈ s, (((1:ℂ)-(a:ℂ)*z i)/((a:ℂ)-z i))) =
      ∫ t in (0:ℝ)..1,
        polarSegment s a (reciprocalCritical (a:ℂ) w) t := by
  let A : ℂ := (a:ℂ)
  let b : ℂ := A⁻¹
  let q : ι → ℂ := reciprocalCritical A w
  let Q : ℂ := ∏ i ∈ s, q i
  let D : ℂ := ∏ i ∈ s, (A-z i)
  let T : ℂ := ∫ t in (0:ℝ)..1, polarSegment s a q t
  have haC : A ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ha0.ne'
  have hn := rootDegreeC_ne_zero s
  have hAb : A*(b-A) = (polarA a:ℂ) := by
    have hcast : (polarA a:ℂ) = 1-A^2 := by
      unfold polarA
      dsimp only [A]
      push_cast
      ring
    rw [hcast]
    dsimp only [b]
    field_simp [haC]
  have hbA : b-A ≠ 0 := by
    intro h
    have hpos := polarA_pos a ha0 ha1
    have hne := Complex.ofReal_ne_zero.mpr hpos.ne'
    apply hne
    rw [← hAb, h, mul_zero]
  have hNum :
      (∏ i ∈ s, ((1:ℂ)-A*z i)) =
        A^s.card*(∏ i ∈ s, (b-z i)) := by
    calc
      _ = ∏ i ∈ s, A*(b-z i) := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [b]
        field_simp [haC]
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hSeg (t : ℝ) :
      polarSegment s a q t =
        A^s.card*normalizedSegment s A b q t := by
    unfold polarSegment normalizedSegment
    calc
      _ = ∏ i ∈ s, A*((1:ℂ)+(t:ℂ)*(b-A)*q i) := by
        apply Finset.prod_congr rfl
        intro i _
        change A+((polarA a*t:ℝ):ℂ)*q i = _
        calc
          _ = A+(t:ℂ)*(polarA a:ℂ)*q i := by
            push_cast
            ring
          _ = _ := by rw [← hAb]; ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hT :
      T = A^s.card *
        (∫ t in (0:ℝ)..1, normalizedSegment s A b q t) := by
    dsimp only [T]
    have he :
        (fun t : ℝ => polarSegment s a q t) =
        (fun t : ℝ => A^s.card*normalizedSegment s A b q t) :=
      funext hSeg
    rw [he, intervalIntegral.integral_const_mul]
  have h := weighted_segment_identity s A z w hd haw b
  change (rootedPolynomial s A z).eval b*Q =
      (b-A)*rootDegreeC s *
        (∫ t in (0:ℝ)..1, normalizedSegment s A b q t) at h
  rw [rootedPolynomial_eval] at h
  have hcancel :
      (∏ i ∈ s, (b-z i))*Q = rootDegreeC s *
        (∫ t in (0:ℝ)..1, normalizedSegment s A b q t) :=
    mul_left_cancel₀ hbA (by simpa only [mul_assoc] using h)
  have hweighted :
      (∏ i ∈ s, ((1:ℂ)-A*z i))*Q = rootDegreeC s*T := by
    rw [hNum, hT]
    calc
      _ = A^s.card*((∏ i ∈ s, (b-z i))*Q) := by ring
      _ = _ := by rw [hcancel]; ring
  have hDQ : D*Q = rootDegreeC s :=
    weighted_product_identity s A z w hd haw
  have hD0 : D ≠ 0 := by
    intro h
    have hh := hDQ
    rw [h, zero_mul] at hh
    exact hn hh.symm
  have hQ0 : Q ≠ 0 := by
    intro h
    have hh := hDQ
    rw [h, mul_zero] at hh
    exact hn hh.symm
  have hnumEq :
      (∏ i ∈ s, ((1:ℂ)-A*z i)) = T*D := by
    apply mul_right_cancel₀ hQ0
    calc
      _ = rootDegreeC s*T := hweighted
      _ = _ := by rw [← hDQ]; ring
  rw [Finset.prod_div_distrib]
  exact (div_eq_iff hD0).mpr hnumEq

/-! ## Assembly of the identities -/

theorem polar_origin_identities_of_factorization
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hd : DerivativeFactorization s (a:ℂ) z w)
    (haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0) :
    PolarOriginIdentities s a z
      (reciprocalCritical (a:ℂ) w) :=
  ⟨polar_integral_from_factorization s a z w ha0 ha1 hd haw,
    origin_integral_from_factorization s a z w ha0 hd haw,
    origin_endpoint_from_factorization s a z w hd haw,
    centroid_reciprocal_identity s a z w hs hd⟩

/-! ## Strict Sendov for a factorized polynomial at a real interior zero -/

theorem strict_sendov_factorized_real
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℝ) (z w : ι → ℂ)
    (hs : 0 < s.card)
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    (hd : DerivativeFactorization s (a:ℂ) z w) :
    ∃ i ∈ s, ‖w i-(a:ℂ)‖ < 1 := by
  by_contra! h
  have hdist : ∀ i ∈ s, 1 ≤ ‖(a:ℂ)-w i‖ := by
    intro i hi
    rw [norm_sub_rev]
    exact h i hi
  have haw : ∀ i ∈ s, (a:ℂ)-w i ≠ 0 := by
    intro i hi he
    have hh := hdist i hi
    rw [he, norm_zero] at hh
    norm_num at hh
  let q : ι → ℂ := reciprocalCritical (a:ℂ) w
  have hq : ∀ i ∈ s, ‖q i‖ ≤ 1 := by
    intro i hi
    dsimp only [q, reciprocalCritical]
    rw [norm_inv, ← one_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (haw i hi))).2
    simpa using hdist i hi
  have hq0 : ∀ i ∈ s, q i ≠ 0 :=
    fun i hi => inv_ne_zero (haw i hi)
  by_cases hzero : a = 0
  · have hJ :
        joinedProd s (fun i => (a:ℂ)-z i) q =
          rootDegreeC s := by
      unfold joinedProd
      exact weighted_product_identity s (a:ℂ) z w hd haw
    have hz' : ∀ i ∈ s, ‖(a:ℂ)-z i‖ ≤ 1 := by
      intro i hi
      rw [hzero]
      simpa using hz i hi
    have hb :=
      joined_prod_norm_le_one s (fun i => (a:ℂ)-z i) q hz' hq
    rw [hJ, rootDegreeC_norm] at hb
    have hsR : (0:ℝ) < (s.card:ℝ) := by
      exact_mod_cast hs
    linarith only [hb, hsR]
  · have haPos : 0 < a :=
      lt_of_le_of_ne ha0 (Ne.symm hzero)
    exact finite_polar_origin_contradiction
      s a z q hs haPos ha1 hz hq hq0
      (other_root_differences_ne_zero s (a:ℂ) z w hd haw)
      (polar_origin_identities_of_factorization
        s a z w hs haPos ha1 hd haw)

/-! ## Factorization with the leading coefficient retained -/

private theorem complex_root_quotient
    (P : Polynomial ℂ) (a : ℂ)
    (hP : P ≠ 0) (ha : P.eval a = 0) :
    ∃ Q : Polynomial ℂ,
      P = (X - C a)*Q ∧
      Q.leadingCoeff = P.leadingCoeff ∧
      Q.natDegree+1 = P.natDegree := by
  have har : P.IsRoot a := ha
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr har
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hP
    rw [hQ, h, mul_zero]
  have hX : (X-C a : Polynomial ℂ).Monic :=
    Polynomial.monic_X_sub_C a
  have hXlc : (X-C a : Polynomial ℂ).leadingCoeff = 1 := hX
  have hQlc : Q.leadingCoeff = P.leadingCoeff := by
    calc
      Q.leadingCoeff = ((X-C a)*Q).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, hXlc, one_mul]
      _ = P.leadingCoeff :=
        congrArg (fun R : Polynomial ℂ => R.leadingCoeff) hQ.symm
  have hdeg : P.natDegree = 1+Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hX.ne_zero hQ0,
      Polynomial.natDegree_X_sub_C]
  exact ⟨Q, hQ, hQlc, by omega⟩

/-- Factorization of a complex polynomial, indexed with multiplicity. -/
theorem complex_factorization_fin
    (n : ℕ) (P : Polynomial ℂ)
    (hn : P.natDegree = n) :
    ∃ z : Fin n → ℂ,
      P = C P.leadingCoeff * rootPolynomial Finset.univ z := by
  have hl : P.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hn]
  rw [← hl]
  refine ⟨fun i => P.roots.toList[i.val], ?_⟩
  unfold rootPolynomial
  rw [Fin.prod_univ_fun_getElem P.roots.toList (fun x => X - C x),
    Multiset.prod_map_toList]
  exact (IsAlgClosed.splits P).eq_prod_roots

private theorem indexed_root_eval_zero
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (i : ι) (hi : i ∈ s) :
    (rootPolynomial s z).eval (z i) = 0 := by
  rw [rootPolynomial_eval,
    ← Finset.mul_prod_erase s (fun j => z i-z j) hi,
    sub_self, zero_mul]

/-! ## Removing the factorization hypothesis -/

private theorem strict_sendov_real_of_degree
    (m : ℕ) (P : Polynomial ℂ) (a : ℝ)
    (hm : 0 < m) (hdeg : P.natDegree = m+1)
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ha : P.eval (a:ℂ) = 0)
    (hroots : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖w-(a:ℂ)‖ < 1 := by
  have hP0 : P ≠ 0 := by
    intro h
    simp [h] at hdeg
  let s : Finset (Fin m) := Finset.univ
  have hs : s.card = m := by simp [s]
  have hs0 : 0 < s.card := by simpa only [hs] using hm

  -- Remove the distinguished root and enumerate the remaining roots.
  obtain ⟨Q, hPQ, hQlc, hQdeg⟩ :=
    complex_root_quotient P (a:ℂ) hP0 ha
  have hQm : Q.natDegree = m := by omega
  obtain ⟨z, hz⟩ := complex_factorization_fin m Q hQm
  have hQz : Q = C P.leadingCoeff * rootPolynomial s z := by
    simpa only [s, hQlc] using hz
  have hPf : P = C P.leadingCoeff * rootedPolynomial s (a:ℂ) z := by
    calc
      P = (X-C (a:ℂ))*Q := hPQ
      _ = (X-C (a:ℂ))*(C P.leadingCoeff * rootPolynomial s z) :=
        congrArg (fun R : Polynomial ℂ => (X-C (a:ℂ))*R) hQz
      _ = C P.leadingCoeff * rootedPolynomial s (a:ℂ) z := by
        unfold rootedPolynomial
        ring

  -- Enumerate all critical points, retaining their multiplicities.
  have hDdeg : P.derivative.natDegree = m := by
    rw [natDegree_derivative, hdeg, Nat.add_sub_cancel]
  obtain ⟨w, hw⟩ := complex_factorization_fin m P.derivative hDdeg
  have hN : rootDegreeC s = (m:ℂ)+1 := by
    rw [rootDegreeC, rootCountC_eq_natCast, hs]
  have hDlc : P.derivative.leadingCoeff = P.leadingCoeff * rootDegreeC s := by
    rw [leadingCoeff_derivative, hdeg, Nat.cast_succ, hN]
  have hw' : P.derivative =
      C (P.leadingCoeff * rootDegreeC s) * rootPolynomial s w := by
    simpa only [s, hDlc] using hw

  -- Cancel the nonzero leading coefficient. This is the monic reduction.
  have hDiff : P.derivative =
      C P.leadingCoeff * (rootedPolynomial s (a:ℂ) z).derivative := by
    rw [← derivative_C_mul]
    exact congrArg Polynomial.derivative hPf
  have hc0 : (C P.leadingCoeff : Polynomial ℂ) ≠ 0 :=
    C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP0)
  have hd : DerivativeFactorization s (a:ℂ) z w := by
    change (rootedPolynomial s (a:ℂ) z).derivative =
      C (rootDegreeC s) * rootPolynomial s w
    apply mul_left_cancel₀ hc0
    calc
      C P.leadingCoeff * (rootedPolynomial s (a:ℂ) z).derivative =
          P.derivative := hDiff.symm
      _ = C (P.leadingCoeff * rootDegreeC s) * rootPolynomial s w := hw'
      _ = C P.leadingCoeff * (C (rootDegreeC s) * rootPolynomial s w) := by
        simp only [map_mul, mul_assoc]

  -- Every indexed root satisfies the original disk hypothesis.
  have hzB : ∀ i ∈ s, ‖z i‖ ≤ 1 := by
    intro i hi
    apply hroots (z i)
    have hz0 : (rootedPolynomial s (a:ℂ) z).eval (z i) = 0 := by
      simp only [rootedPolynomial, Polynomial.eval_mul, indexed_root_eval_zero s z i hi, mul_zero]
    have he := congrArg (fun R : Polynomial ℂ => R.eval (z i)) hPf
    simpa only [Polynomial.eval_mul, hz0, mul_zero] using he

  obtain ⟨i, hi, hclose⟩ :=
    strict_sendov_factorized_real s a z w hs0 ha0 ha1 hzB hd
  refine ⟨w i, ?_, hclose⟩
  have he := congrArg (fun R : Polynomial ℂ => R.eval (w i)) hw'
  simpa only [Polynomial.eval_mul, indexed_root_eval_zero s w i hi,
    mul_zero] using he

/-- Strict Sendov for a nonnegative real interior zero, without any
factorization hypotheses. -/
theorem strict_sendov_real
    (P : Polynomial ℂ) (a : ℝ)
    (hdeg : 2 ≤ P.natDegree)
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ha : P.eval (a:ℂ) = 0)
    (hroots : ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖w-(a:ℂ)‖ < 1 := by
  exact strict_sendov_real_of_degree (P.natDegree-1) P a
    (by omega) (by omega) ha0 ha1 ha hroots

/-! ## Rotation and dilation

If the nearest critical point is at distance `R > 1`, a single change of
variable takes the marked root to `‖z₀‖ / R ∈ [0,1)` and the nearest
critical point to distance exactly one. The strict inequality now applies,
even if `z₀` was originally on the boundary.
-/

theorem critical_point_inside_larger_disk (p : ℂ[X]) (hdeg : 2 ≤ p.natDegree)
    (hroots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (z₀ : ℂ) (hz₀ : p.IsRoot z₀) (R : ℝ) (hR : 1 < R) :
    ∃ w : ℂ, p.derivative.IsRoot w ∧ ‖w - z₀‖ < R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let a := ‖z₀‖ / R
  let u := (R : ℂ) * Complex.exp ((z₀.arg : ℂ) * Complex.I)
  have hu : ‖u‖ = R := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_of_nonneg hR0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu0 : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ hR0)
  have hua : u * (a : ℂ) = z₀ := by
    dsimp only [u, a]
    rw [Complex.ofReal_div, mul_right_comm, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR0.ne'),
      Complex.norm_mul_exp_arg_mul_I]
  let Q := p.comp (C u * X)
  have hQ : 2 ≤ Q.natDegree := by
    dsimp only [Q]
    rwa [natDegree_comp, natDegree_C_mul_X u hu0, mul_one]
  have ha : Q.eval (a : ℂ) = 0 := by
    simpa only [Q, eval_comp, eval_mul, eval_C, eval_X, hua] using
      (show p.eval z₀ = 0 from hz₀)
  have hQroots (z : ℂ) (hz : Q.eval z = 0) : ‖z‖ ≤ 1 := by
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X] at hz
    have h := hroots (u*z) hz
    rw [norm_mul, hu] at h
    exact (mul_le_mul_iff_right₀ hR0).mp (by rw [mul_one]; exact h.trans hR.le)
  obtain ⟨v, hv, hvlt⟩ := strict_sendov_real Q a hQ
    (div_nonneg (norm_nonneg _) hR0.le) ((div_lt_one hR0).mpr ((hroots z₀ hz₀).trans_lt hR))
    ha hQroots
  refine ⟨u * v, ?_, ?_⟩
  · simp only [Q, derivative_comp, derivative_C_mul_X, eval_mul, eval_C, eval_comp, eval_X] at hv
    exact (mul_eq_zero.mp hv).resolve_left hu0
  · rw [show u * v - z₀ = u * (v - (a : ℂ)) by rw [mul_sub, hua], norm_mul, hu]
    exact mul_lt_of_lt_one_right hR0 hvlt

end SendovProof
end

theorem solution(p : Polynomial ℂ) (hdeg : 2 ≤ p.natDegree)
    (hroots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (z₀ : ℂ) (hz₀ : p.IsRoot z₀) :
    ∃ w : ℂ, p.derivative.IsRoot w ∧ ‖w - z₀‖ ≤ 1 := by
  classical
  have hd : p.derivative.natDegree ≠ 0 := by
    rw [Polynomial.natDegree_derivative]
    omega
  have hp : p.derivative ≠ 0 := fun h => hd (by rw [h, Polynomial.natDegree_zero])
  have hmem (z : ℂ) : z ∈ p.derivative.roots.toFinset ↔ p.derivative.IsRoot z :=
    Multiset.mem_toFinset.trans (Polynomial.mem_roots hp)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p.derivative (Polynomial.degree_ne_of_natDegree_ne hd)
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image p.derivative.roots.toFinset
    (fun v => ‖v - z₀‖) ⟨z, (hmem z).mpr hz⟩
  refine ⟨w, (hmem w).mp hw, le_of_not_gt fun h => ?_⟩
  obtain ⟨v, hv, hlt⟩ :=
    SendovProof.critical_point_inside_larger_disk p hdeg hroots z₀ hz₀ _ h
  exact hlt.not_ge (hmin v ((hmem v).mpr hv))

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
