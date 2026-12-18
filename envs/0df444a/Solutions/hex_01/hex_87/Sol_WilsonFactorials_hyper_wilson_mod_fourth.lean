-- Prove2me | solution 1 for WilsonFactorials.hyper_wilson_mod_fourth
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:17:07.674943+00:00
-- url     : https://prove2.me/submissions/d49b6db1-0d46-4a23-9033-e9dd23e4749c

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Finset
namespace HyperFourth

def H (n : ℕ) : ℕ := ∏ k ∈ Ico 1 (n + 1), k ^ k
def W (p : ℕ) : ℕ := ((p - 1).factorial + 1) / p

section
variable {R : Type*} [CommRing R]

/-- Cubic binomial expansion with w = 1/3. -/
private lemma even_pow (x w : R) (hx : x ^ 4 = 0) (hw : 3*w = 1) (n : ℕ) :
    ((1 - x) ^ n) ^ 2 = 1 - 2 * n * x + n * (2 * (n : R) - 1) * x ^ 2 -
      w * n * (2 * (n : R) - 1) * (2 * (n : R) - 2) * x ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1 - x) n, mul_pow, ih, Nat.cast_succ]
    linear_combination 4 * (n : R)^2 * x^3 * hw + ((n : R)*(2*n-1)*(4*n*w-4*w+1) - 2*n*w*((n : R)-1)*(2*n-1)*x)*hx

private def D (t w u : R) : R :=
  1 - 2*t + (2-u)*t^2 - w*(2-u)*(2-2*u)*t^3

private lemma local_shift {t w : R} (ht : t ^ 4 = 0) (hw : 3*w = 1)
    (k : ℕ) (u : R) (hu : (k : R) * u = 1) :
    ((k : R) ^ k) ^ 2 * D t w u = ((t - (k : R)) ^ k) ^ 2 := by
  have he : t - (k : R) = -((k : R) * (1 - t * u)) := by
    linear_combination -t * hu
  have hx : (t * u) ^ 4 = 0 := by rw [mul_pow, ht, zero_mul]
  rw [he, pow_right_comm (-_) k 2, neg_sq, pow_right_comm _ 2 k, mul_pow, mul_pow,
    even_pow _ w hx hw]
  congr 1
  unfold D
  linear_combination (2*t - (2*k*u-u+2)*t^2 + 2*w*(2*(k : R)^2*u^2 - 3*k*u^2 + 2*k*u + u^2 - 3*u + 2)*t^3)*hu

/-- Only the first two reciprocal sums enter the correction factor. -/
private lemma prod_D (t w : R) (ht : t ^ 4 = 0) (hw : 3*w = 1)
    (u : ℕ → R) (s : Finset ℕ) :
    (∏ k ∈ s, D t w (u k)) =
      1 - 2 * s.card * t + (2 * (s.card : R) ^ 2 - ∑ k ∈ s, u k) * t ^ 2 +
      (2 * s.card * (∑ k ∈ s, u k) - 4*w*(s.card : R)^3 -
        2*w*(∑ k ∈ s, (u k)^2)) * t^3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk, ih, card_insert_of_notMem hk, Nat.cast_succ, sum_insert hk,
      sum_insert hk]
    unfold D
    have h5 : t^5 = 0 := by rw [pow_succ, ht, zero_mul]
    have h6 : t^6 = 0 := by rw [pow_succ, h5, zero_mul]
    linear_combination (norm := (ring_nf; simp [ht, h5, h6])) 2*(2*(s.card : R)^2 + 2*s.card + u k)*t^3*hw

end

private abbrev A (p : ℕ) := ZMod (p ^ 4)

private lemma fourth (p : ℕ) : (p : A p) ^ 4 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma inv_ok {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    (k : A p) * (k : A p)⁻¹ = 1 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hk
  apply ZMod.coe_mul_inv_eq_one
  exact (hp.coprime_iff_not_dvd.mpr (fun h => hu.not_ge (Nat.le_of_dvd hl h))).symm.pow_right 4

private lemma third {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (3 : A p) * (3 : A p)⁻¹ = 1 := by
  simpa only [Nat.cast_ofNat] using inv_ok hp (k := 3) (mem_Ico.mpr ⟨by decide, ho⟩)

/-- Reduce to the sum of squares in the prime field via inversion. -/
private lemma reciprocal_sq {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (∑ k ∈ Ico 1 p, ((k : A p)⁻¹)^2) * (p : A p)^3 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (show p ∣ p^4 from dvd_pow_self p (by decide)) (ZMod p)
  let e : Equiv (ZMod p) (ZMod p) := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  have hsum : (∑ x : ZMod p, (x⁻¹)^2) = 0 := by
    have h := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)
    exact (e.sum_comp (fun x => x^2)).trans h
  have hr : (∑ k ∈ range p, ((k : ZMod p)⁻¹)^2) = 0 := by
    refine Eq.trans ?_ hsum
    refine sum_bij (fun k _ => (k : ZMod p)) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb he
      simpa only [ZMod.val_cast_of_lt (mem_range.mp ha), ZMod.val_cast_of_lt (mem_range.mp hb)]
        using congrArg ZMod.val he
    · intro b _
      exact ⟨b.val, mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
  rw [← sum_range_add_sum_Ico _ hp.one_le] at hr
  simp at hr
  have hs : f (∑ k ∈ Ico 1 p, ((k : A p)⁻¹)^2) = 0 := by
    rw [map_sum]
    refine Eq.trans (sum_congr rfl ?_) hr
    intro k hk
    have h := congrArg f (inv_ok hp hk)
    rw [map_mul, map_one, map_natCast] at h
    rw [map_pow, ← inv_eq_of_mul_eq_one_right h, inv_pow]
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (∑ k ∈ Ico 1 p, ((k : A p)⁻¹)^2)
  rw [← hn, map_natCast, ZMod.natCast_eq_zero_iff] at hs
  obtain ⟨m, rfl⟩ := hs
  rw [← hn, Nat.cast_mul]
  have h4 := fourth p
  linear_combination (m : A p) * h4

/-- The reflected reciprocal terms cancel after multiplication by p². -/
private lemma reciprocal_sum {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (∑ k ∈ Ico 1 p, (k : A p)⁻¹) * (p : A p) ^ 2 = 0 := by
  let f (k : ℕ) := (k : A p)⁻¹ * (p : A p) ^ 2
  have hrev : (∑ k ∈ Ico 1 p, f (p - k)) = ∑ k ∈ Ico 1 p, f k := by
    simpa using sum_Ico_reflect f 1 (m := p) (n := p) (Nat.le_succ p)
  have hc : (2 : A p) * (∑ k ∈ Ico 1 p, f k) = 0 := by
    have hs := reciprocal_sq hp ho
    rw [sum_mul] at hs
    rw [← add_zero (2 * _), ← hs, two_mul]
    nth_rw 1 [← hrev]
    rw [← sum_add_distrib, ← sum_add_distrib, hs]
    apply sum_eq_zero
    intro k hk
    have hj : p - k ∈ Ico 1 p := by
      rw [mem_Ico] at hk ⊢
      omega
    let a := (k : A p)⁻¹
    let b := ((↑(p - k) : A p))⁻¹
    have h1 : (k : A p) * a = 1 := inv_ok hp hk
    have h2 : ((p : A p) - k) * b = 1 := by
      rw [← Nat.cast_sub (mem_Ico.mp hk).2.le]
      exact inv_ok hp hj
    change b * (p : A p) ^ 2 + a * (p : A p) ^ 2 + a^2 * (p : A p)^3 = 0
    have hab : a + b = (p : A p)*a*b := by
      linear_combination -b*h1 - a*h2
    linear_combination ((p : A p)^2 + a*(p : A p)^3)*hab + a^2*b*fourth p
  have htwo : (2 : A p) * (2 : A p)⁻¹ = 1 := by
    simpa only [Nat.cast_ofNat] using inv_ok hp (k := 2) (mem_Ico.mpr ⟨by decide, by omega⟩)
  rw [sum_mul]
  change (∑ k ∈ Ico 1 p, f k) = 0
  rw [← one_mul (∑ k ∈ Ico 1 p, f k), ← htwo, mul_comm (2 : A p), mul_assoc, hc, mul_zero]

/-- The product of all local corrections, multiplied by 3. -/
private lemma correction {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    3 * (∏ k ∈ Ico 1 p, D (p : A p) (3 : A p)⁻¹ (k : A p)⁻¹) =
      3 + 6*(p : A p) - 8*(p : A p)^3 := by
  rw [prod_D _ _ (fourth p) (third hp ho), Nat.card_Ico, Nat.cast_sub hp.one_le, Nat.cast_one]
  let t : A p := p
  let w := (3 : A p)⁻¹
  linear_combination 4*t^3 * third hp ho + (6-36*w+36*w*t-12*w*t^2)*fourth p +
    3*(-1+2*(t-1)*t)*reciprocal_sum hp ho - 6*w*reciprocal_sq hp ho

private lemma reflect_prod {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) :
    (∏ k ∈ Ico 1 p, f (p - k)) = ∏ k ∈ Ico 1 p, f k := by
  simpa using prod_Ico_reflect f 1 (m := p) (n := p) (Nat.le_succ p)

private lemma pair {p k : ℕ} (hp : p.Prime) (ho : 3 < p) (hk : k ∈ Ico 1 p) :
    (((k : A p) ^ k) ^ 2 * D (p : A p) (3 : A p)⁻¹ (k : A p)⁻¹) *
      (((↑(p - k) : A p) ^ (p - k)) ^ 2) = ((↑(p - k) : A p) ^ p) ^ 2 := by
  have h := (mem_Ico.mp hk).2.le
  rw [local_shift (fourth p) (third hp ho) k _ (inv_ok hp hk), ← Nat.cast_sub h, ← mul_pow,
    ← pow_add, Nat.add_sub_of_le h]

/-- Reflection converts the corrected hyperfactorial into an ordinary factorial. -/
theorem reflection {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (3 + 6 * (p : ZMod (p ^ 4)) - 8 * (p : ZMod (p ^ 4))^3) * (H (p - 1) : ZMod (p ^ 4)) ^ 4 =
      3 * (((p - 1).factorial : ZMod (p ^ 4)) ^ p) ^ 2 := by
  have h := prod_congr (s₁ := Ico 1 p) rfl (fun k hk => pair hp ho hk)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow,
    prod_pow, reflect_prod p (fun k => (k : A p) ^ k), prod_pow, prod_pow,
    reflect_prod p (fun k => (k : A p))] at h
  unfold H
  rw [← prod_Ico_id_eq_factorial, Nat.sub_add_cancel hp.one_le, prod_natCast, prod_natCast]
  simp only [Nat.cast_pow]
  rw [← correction hp ho, ← h]
  ring

/-- The first nonconstant term records the Wilson quotient q. -/
theorem quotient_formula {p q : ℕ} (hp : p.Prime) (ho : 3 < p)
    (hq : (p - 1).factorial + 1 = p * q) :
    (3 + 6 * (p : ZMod (p ^ 4)) - 8 * (p : ZMod (p ^ 4))^3) * (H (p - 1) : ZMod (p ^ 4)) ^ 4 =
      3 - (p : ZMod (p ^ 4)) ^ 2 * (3 * q * (2 + (p : ZMod (p ^ 4))*q)) := by
  have hf : ((p - 1).factorial : A p) = -(1 - (p : A p) * q) := by
    have hc := congrArg (fun n : ℕ => (n : A p)) hq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hc
    rw [← hc]
    ring
  have hx : ((p : A p) * q) ^ 4 = 0 := by rw [mul_pow, fourth, zero_mul]
  rw [reflection hp ho, hf, pow_right_comm _ p 2, neg_sq, pow_right_comm _ 2 p,
    even_pow _ _ hx (third hp ho)]
  let t : A p := p
  let w := (3 : A p)⁻¹
  linear_combination (6*(q : A p)^2 - 3*w*(2*t-1)*(2*t-2)*(q : A p)^3)*fourth p

private lemma wilson {p : ℕ} (hp : p.Prime) :
    (p - 1).factorial + 1 = p * W p := by
  let : Fact p.Prime := ⟨hp⟩
  apply Eq.symm
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma,
    neg_add_cancel]

/-- The fourth-power congruence with the Wilson quotient defined by division. -/
theorem hyperfactorial_mod_fourth {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    (3 + 6*(p : ℤ) - 8*(p : ℤ)^3) * (H (p-1) : ℤ)^4 ≡
      3 - 6*(p : ℤ)^2 * W p - 3*(p : ℤ)^3 * (W p : ℤ)^2 [ZMOD (p : ℤ)^4] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [quotient_formula hp ho (wilson hp)]
  ring

/-- A stronger divisibility condition than being a Wilson prime. -/
theorem factorial_cube_iff {p : ℕ} (hp : p.Prime) (ho : 3 < p) :
    p^3 ∣ (p-1).factorial + 1 ↔
      (3 + 6*(p : ℤ) - 8*(p : ℤ)^3) * (H (p-1) : ℤ)^4 ≡ 3 [ZMOD (p : ℤ)^4] := by
  have hc : Nat.Coprime (p^2) 3 := by
    exact (hp.coprime_iff_not_dvd.mpr (fun h => ho.not_ge (Nat.le_of_dvd (by decide) h))).pow_left 2
  have hd : Nat.Coprime (p^2) (2 + p*W p) := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd, Nat.dvd_add_left (Nat.dvd_mul_right p (W p))]
    exact fun h => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)
  have hl : p^3 ∣ (p-1).factorial + 1 ↔ p^2 ∣ W p := by
    rw [wilson hp, pow_succ' p 2, Nat.mul_dvd_mul_iff_left hp.pos]
  have hr : p^4 ∣ p^2 * (3 * W p * (2 + p*W p)) ↔ p^2 ∣ W p := by
    rw [show p^4 = p^2 * p^2 by ring, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2),
      hd.dvd_mul_right, hc.dvd_mul_left]
  rw [hl, ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [quotient_formula hp ho (wilson hp), sub_eq_self, ← hr, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

end HyperFourth

theorem solution (p : ℕ) (hp : p.Prime) (ho : 3 < p) :
    let H := WilsonFactorials.hyperFactorial (p - 1)
    let W := ((p - 1).factorial + 1) / p
    let C := 3 + 6*(p : ℤ) - 8*(p : ℤ)^3
    (C * (H : ℤ)^4 ≡ 3 - 6*(p : ℤ)^2 * W - 3*(p : ℤ)^3 * (W : ℤ)^2 [ZMOD (p : ℤ)^4]) ∧
    (p^3 ∣ (p - 1).factorial + 1 ↔ C * (H : ℤ)^4 ≡ 3 [ZMOD (p : ℤ)^4]) := by
  simpa only [HyperFourth.H, HyperFourth.W, Ico_add_one_right_eq_Icc,
    WilsonFactorials.hyperFactorial] using
    And.intro (HyperFourth.hyperfactorial_mod_fourth hp ho) (HyperFourth.factorial_cube_iff hp ho)
