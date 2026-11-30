-- Prove2me | solution 1 for LefebvreVariations.ramanujan_cosine_series_modulus_four
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T20:24:52.428207+00:00
-- url     : https://prove2.me/submissions/d2f72d4f-e62e-4719-a554-1c27e01da40c

import Mathlib

open Real

namespace RamW

lemma cos_formula (m : ℕ) : Real.cos (π * (m : ℝ) ^ 2 / 4) =
    if 4 ∣ m then 1 else if 2 ∣ m then -1 else Real.sqrt 2 / 2 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
  have e : π * ((4 * q + r : ℕ) : ℝ) ^ 2 / 4 = π * (r : ℝ) ^ 2 / 4 + ((2 * q ^ 2 + q * r : ℕ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [e, Real.cos_add_nat_mul_two_pi]
  interval_cases r
  · simp
  · have h1 : ¬ 4 ∣ 4 * q + 1 := by omega
    have h2 : ¬ 2 ∣ 4 * q + 1 := by omega
    simp only [h1, h2, if_false]
    norm_num
  · have h1 : ¬ 4 ∣ 4 * q + 2 := by omega
    have h2 : 2 ∣ 4 * q + 2 := by omega
    simp only [h1, h2, if_false, if_true]
    norm_num
  · have h1 : ¬ 4 ∣ 4 * q + 3 := by omega
    have h2 : ¬ 2 ∣ 4 * q + 3 := by omega
    simp only [h1, h2, if_false]
    have : π * ((3 : ℕ) : ℝ) ^ 2 / 4 = π / 4 + ((1 : ℕ) : ℝ) * (2 * π) := by push_cast; ring
    rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]

noncomputable def e (k : ℕ) (m : ℕ) : ℝ := if k ∣ m then 1 / (m : ℝ) ^ 2 else 0

lemma hasSum_e (k : ℕ) (hk : 0 < k) : HasSum (e k) (1 / (k : ℝ) ^ 2 * (π ^ 2 / 6)) := by
  have hinj : Function.Injective (fun n : ℕ => k * n) := fun a b h => by
    simpa [hk.ne'] using h
  rw [← hinj.hasSum_iff]
  · have : (e k ∘ fun n => k * n) = fun n : ℕ => 1 / (k : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by
      funext n
      simp only [Function.comp, e, dvd_mul_right, if_true]
      push_cast
      rw [mul_pow, one_div_mul_one_div]
    rw [this]
    exact hasSum_zeta_two.mul_left _
  · intro m hm
    simp only [e]
    rw [if_neg]
    rintro ⟨c, rfl⟩
    exact hm ⟨c, rfl⟩

end RamW

open RamW in
theorem solution :
    HasSum (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / 4) / ((n : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 6
        - Real.pi ^ 2 / Real.sqrt 4
          * ∑ r ∈ Finset.Icc (1 : ℕ) 4,
              (r : ℝ) / 4 * (1 - (r : ℝ) / 4)
                * Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / 4)) := by
  set g : ℕ → ℝ := fun m => Real.cos (π * (m : ℝ) ^ 2 / 4) / (m : ℝ) ^ 2 with hg
  have hdecomp : g = fun m => Real.sqrt 2 / 2 * e 1 m - (Real.sqrt 2 / 2 + 1) * e 2 m + 2 * e 4 m := by
    funext m
    simp only [hg, e, cos_formula, one_dvd, if_true]
    by_cases h4 : 4 ∣ m
    · have h2 : 2 ∣ m := dvd_trans (by norm_num) h4
      simp only [h4, h2, if_true]; ring
    · by_cases h2 : 2 ∣ m
      · simp only [h4, h2, if_true, if_false]; ring
      · simp only [h4, h2, if_false]; ring
  have hS : HasSum g (Real.sqrt 2 / 2 * (1 / ((1:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))
      - (Real.sqrt 2 / 2 + 1) * (1 / ((2:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))
      + 2 * (1 / ((4:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))) := by
    rw [hdecomp]
    exact (((hasSum_e 1 (by norm_num)).mul_left _).sub ((hasSum_e 2 (by norm_num)).mul_left _)).add
      ((hasSum_e 4 (by norm_num)).mul_left _)
  have hg0 : g 0 = 0 := by simp [hg]
  have hshift : HasSum (fun n : ℕ => g (n + 1)) (Real.sqrt 2 / 2 * (1 / ((1:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))
      - (Real.sqrt 2 / 2 + 1) * (1 / ((2:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))
      + 2 * (1 / ((4:ℕ):ℝ) ^ 2 * (π ^ 2 / 6))) := by
    have := (hasSum_nat_add_iff' 1).mpr hS
    simpa [hg0] using this
  have hfun : (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / 4) / ((n : ℝ) + 1) ^ 2) =
      fun n : ℕ => g (n + 1) := by
    funext n; simp [hg]
  rw [hfun]
  convert hshift using 1
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hsq4, hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  have s1 : Real.sin (π / 4 + π * (1 : ℝ) ^ 2 / 4) = 1 := by
    rw [show π / 4 + π * (1 : ℝ) ^ 2 / 4 = π / 2 by ring, Real.sin_pi_div_two]
  have s2 : Real.sin (π / 4 + π * (2 : ℝ) ^ 2 / 4) = -(Real.sqrt 2 / 2) := by
    rw [show π / 4 + π * (2 : ℝ) ^ 2 / 4 = π / 4 + π by ring, Real.sin_add_pi, Real.sin_pi_div_four]
  have s3 : Real.sin (π / 4 + π * (3 : ℝ) ^ 2 / 4) = 1 := by
    rw [show π / 4 + π * (3 : ℝ) ^ 2 / 4 = π / 2 + ((1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  rw [s1, s2, s3]
  ring
