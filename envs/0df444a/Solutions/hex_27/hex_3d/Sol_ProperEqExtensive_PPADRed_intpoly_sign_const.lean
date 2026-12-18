-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.intpoly_sign_const
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:03:37.581721+00:00
-- url     : https://prove2.me/submissions/68fb3f17-a75b-4528-a782-cc6259ad5204

import Mathlib

namespace ProperEqExtensive.PPADRedIPR

open Polynomial

lemma ipr_abs_eval_le (q : Polynomial ℤ) (H : ℕ) (hH : ∀ i, |q.coeff i| ≤ H) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |(q.map (Int.castRingHom ℝ)).eval t| ≤ H / (1 - t) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  have h1 : 0 < 1 - t := by linarith
  calc |∑ i ∈ Finset.range (q.natDegree + 1), (Int.castRingHom ℝ) (q.coeff i) * t ^ i|
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |(Int.castRingHom ℝ) (q.coeff i) * t ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), (H : ℝ) * t ^ i := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 i)]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht0 i)
        have := hH i
        simp only [eq_intCast]
        rw [← Int.cast_abs]
        exact_mod_cast this
    _ = H * ∑ i ∈ Finset.range (q.natDegree + 1), t ^ i := by rw [Finset.mul_sum]
    _ ≤ H / (1 - t) := by
        rw [le_div_iff₀ h1, mul_assoc]
        apply mul_le_of_le_one_right (by positivity)
        have := geom_sum_mul t (q.natDegree + 1)
        have h2 : (∑ i ∈ Finset.range (q.natDegree + 1), t ^ i) * (1 - t) = 1 - t ^ (q.natDegree + 1) := by
          rw [← neg_sub t 1, mul_neg, this]; ring
        rw [h2]
        linarith [pow_nonneg ht0 (q.natDegree + 1)]

theorem ipr_main (p : Polynomial ℤ) (hp : p ≠ 0) (H : ℕ) (hH : ∀ i, |p.coeff i| ≤ H)
    (t : ℝ) (ht0 : 0 < t) (ht : t * (H + 1) < 1) :
    (p.map (Int.castRingHom ℝ)).eval t ≠ 0 := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
  have ht1 : t < 1 := by nlinarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  have hdecomp : p = X * p.divX + C (p.coeff 0) := (X_mul_divX_add p).symm
  have hev : (p.map (Int.castRingHom ℝ)).eval t
      = t * (p.divX.map (Int.castRingHom ℝ)).eval t + (p.coeff 0 : ℝ) := by
    conv_lhs => rw [hdecomp]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have hH' : ∀ i, |p.divX.coeff i| ≤ H := fun i => by rw [coeff_divX]; exact hH (i + 1)
  by_cases h0 : p.coeff 0 = 0
  · have hq : p.divX ≠ 0 := by
      intro hq
      apply hp
      rw [hdecomp, hq, h0]; simp
    have hdeg : p.divX.natDegree < d := by
      rw [natDegree_divX_eq_natDegree_tsub_one, ← hd]
      have : p.natDegree ≠ 0 := by
        intro hz
        apply hp
        rw [eq_C_of_natDegree_eq_zero hz, h0]; simp
      omega
    rw [hev, h0]
    simp only [Int.cast_zero, add_zero]
    exact mul_ne_zero ht0.ne' (ih _ hdeg p.divX hq hH' rfl)
  · rw [hev]
    have hb := ipr_abs_eval_le p.divX H hH' t ht0.le ht1
    have hc : (1 : ℝ) ≤ |(p.coeff 0 : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    have h1 : 0 < 1 - t := by linarith
    have hlt : t * (H / (1 - t)) < 1 := by
      rw [mul_div_assoc', div_lt_one h1]; linarith
    intro heq
    have : |t * (p.divX.map (Int.castRingHom ℝ)).eval t| = |(p.coeff 0 : ℝ)| := by
      rw [show t * (p.divX.map (Int.castRingHom ℝ)).eval t = -(p.coeff 0 : ℝ) by linarith, abs_neg]
    rw [abs_mul, abs_of_pos ht0] at this
    nlinarith [mul_le_mul_of_nonneg_left hb ht0.le]

theorem ipr_sign (p : Polynomial ℤ) (hp : p ≠ 0) (H : ℕ) (hH : ∀ i, |p.coeff i| ≤ H)
    (s t : ℝ) (hs0 : 0 < s) (hs : s * (H + 1) < 1) (ht0 : 0 < t) (ht : t * (H + 1) < 1) :
    (0 < (p.map (Int.castRingHom ℝ)).eval s ↔ 0 < (p.map (Int.castRingHom ℝ)).eval t) := by
  set f : ℝ → ℝ := fun x => (p.map (Int.castRingHom ℝ)).eval x with hf
  have hcont : Continuous f := (p.map (Int.castRingHom ℝ)).continuous
  have hnz : ∀ x : ℝ, 0 < x → x * (H + 1) < 1 → f x ≠ 0 := fun x hx0 hx => ipr_main p hp H hH x hx0 hx
  have key : ∀ a b : ℝ, 0 < a → a * (H + 1) < 1 → 0 < b → b * (H + 1) < 1 → a ≤ b →
      (0 < f a ↔ 0 < f b) := by
    intro a b ha0 ha hb0 hb hab
    have hmem : ∀ x ∈ Set.Icc a b, 0 < x ∧ x * (H + 1) < 1 := by
      intro x hx
      refine ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt ?_ hb⟩
      exact mul_le_mul_of_nonneg_right hx.2 (by positivity)
    constructor
    · intro hfa
      by_contra hfb
      push Not at hfb
      have := intermediate_value_Icc' hab hcont.continuousOn ⟨hfb, hfa.le⟩
      obtain ⟨c, hc, hc0⟩ := this
      exact hnz c (hmem c hc).1 (hmem c hc).2 hc0
    · intro hfb
      by_contra hfa
      push Not at hfa
      have := intermediate_value_Icc hab hcont.continuousOn ⟨hfa, hfb.le⟩
      obtain ⟨c, hc, hc0⟩ := this
      exact hnz c (hmem c hc).1 (hmem c hc).2 hc0
  rcases le_total s t with hst | hts
  · exact key s t hs0 hs ht0 ht hst
  · exact (key t s ht0 ht hs0 hs hts).symm

end ProperEqExtensive.PPADRedIPR

open ProperEqExtensive.PPADRedIPR in
theorem solution (p : Polynomial ℤ) (hp : p ≠ 0) (H : ℕ) (hH : ∀ i, |p.coeff i| ≤ H) (s t : ℝ) (hs0 : 0 < s) (hs : s * (H + 1) < 1) (ht0 : 0 < t) (ht : t * (H + 1) < 1) : (0 < (p.map (Int.castRingHom ℝ)).eval s ↔ 0 < (p.map (Int.castRingHom ℝ)).eval t) :=
  ipr_sign p hp H hH s t hs0 hs ht0 ht
