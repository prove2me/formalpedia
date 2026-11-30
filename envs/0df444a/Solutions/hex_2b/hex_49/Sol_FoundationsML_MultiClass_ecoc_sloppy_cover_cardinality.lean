-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_sloppy_cover_cardinality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:02:18.619449+00:00
-- url     : https://prove2.me/submissions/87b96cb6-8ead-4a97-8acb-3a0178f148cb

import Mathlib
import Theorems.hex_5a.hex_74.Thm_FoundationsML_RademacherVC_sauer_lemma

open FoundationsML.RademacherVC

namespace HCAux

lemma sum_choose_le (d n : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (∑ i ∈ Finset.range (d + 1), (n.choose i : ℝ)) ≤ (Real.exp 1 * n / d) ^ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hd hdn)
  have hdnR : (d : ℝ) ≤ n := by exact_mod_cast hdn
  set x : ℝ := d / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hq : 1 ≤ (n : ℝ) / d := by rw [le_div_iff₀ hdR]; linarith
  calc (∑ i ∈ Finset.range (d + 1), (n.choose i : ℝ))
      ≤ ∑ i ∈ Finset.range (d + 1), (n.choose i : ℝ) * ((n : ℝ) / d) ^ d * x ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have : 1 ≤ ((n : ℝ) / d) ^ d * x ^ i := by
          have e : ((n : ℝ) / d) ^ d * x ^ i = ((n : ℝ) / d) ^ (d - i) := by
            have hs : ((n : ℝ) / d) ^ d = ((n : ℝ) / d) ^ (d - i) * ((n : ℝ) / d) ^ i := by
              rw [← pow_add]; congr 1; omega
            rw [hs, hx, mul_assoc, ← mul_pow]
            rw [show (n : ℝ) / d * (d / n) = 1 by field_simp, one_pow, mul_one]
          rw [e]; exact one_le_pow₀ hq
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by positivity) this
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((n : ℝ) / d) ^ d * x ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun i _ _ => by positivity
    _ = ((n : ℝ) / d) ^ d * (1 + x) ^ n := by
        rw [show (1 + x) = x + 1 by ring, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one]; ring
    _ ≤ ((n : ℝ) / d) ^ d * Real.exp 1 ^ d := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (1 + x) ^ n ≤ Real.exp x ^ n := by
              apply pow_le_pow_left₀ (by positivity)
              have := Real.add_one_le_exp x; linarith
          _ = Real.exp 1 ^ d := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hx]
              congr 1; field_simp
    _ = (Real.exp 1 * n / d) ^ d := by rw [← mul_pow]; congr 1; ring

end HCAux

open HCAux in
theorem solution {Z : Type*} (H : Set (Z → Bool)) (d : ℕ) (hH : HasVCDim H d) (hd : 0 < d)
    (n : ℕ) (hdn : d ≤ n) (z : Fin n → Z) (N : ℕ) (ε : ℝ) (ℓ : ℕ) :
    ∃ H' : Finset (Z → Bool), (↑H' : Set (Z → Bool)) ⊆ H ∧
      (∀ h ∈ H, ∃ h' ∈ H', ∀ i, h' (z i) = h (z i)) ∧
      (H'.card : ℝ) ≤ (Real.exp 1 * n / d) ^ d ∧
      ((Fintype.card (Fin N → H')) * ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ : ℝ) ≤
        (Real.exp 1 * n / d) ^ (d * N) * ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ := by
  classical
  set P := (Finset.univ : Finset (Fin n → Bool)).filter (fun t => ∃ h ∈ H, t = h ∘ z) with hP
  have hrep : ∀ t ∈ P, ∃ h ∈ H, t = h ∘ z := fun t ht => (Finset.mem_filter.1 ht).2
  choose! rep hrepH hrepEq using hrep
  set H' := P.image rep with hH'
  have hPcard : (P.card : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
    have h1 : P.card = Nat.card {t : Fin n → Bool // ∃ h ∈ H, t = h ∘ z} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Nat.card {t : Fin n → Bool // ∃ h ∈ H, t = h ∘ z} ≤ GrowthFunction H n := by
      unfold GrowthFunction
      refine le_ciSup (f := fun x : Fin n → Z =>
        Nat.card {t : Fin n → Bool // ∃ h ∈ H, t = h ∘ x}) ⟨2 ^ n, ?_⟩ z
      rintro _ ⟨x, rfl⟩
      calc Nat.card {t : Fin n → Bool // ∃ h ∈ H, t = h ∘ x} ≤ Nat.card (Fin n → Bool) :=
            Finite.card_subtype_le _
        _ = 2 ^ n := by simp [Nat.card_eq_fintype_card]
    have h3 := sauer_lemma H d hH n
    have h4 := sum_choose_le d n hd hdn
    have : (P.card : ℝ) ≤ ∑ i ∈ Finset.range (d + 1), (n.choose i : ℝ) := by
      exact_mod_cast (h1 ▸ h2).trans h3
    linarith
  have hH'card : (H'.card : ℝ) ≤ (Real.exp 1 * n / d) ^ d :=
    le_trans (by exact_mod_cast Finset.card_image_le) hPcard
  refine ⟨H', ?_, ?_, hH'card, ?_⟩
  · intro h hh
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hh
    exact hrepH t ht
  · intro h hh
    have ht : h ∘ z ∈ P := by simp [hP]; exact ⟨h, hh, rfl⟩
    refine ⟨rep (h ∘ z), Finset.mem_image_of_mem _ ht, fun i => ?_⟩
    have := congrFun (hrepEq _ ht) i
    simp only [Function.comp] at this
    exact this.symm
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH'card N
