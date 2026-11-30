-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_random_code_expected_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:01:34.27145+00:00
-- url     : https://prove2.me/submissions/0138e4f8-b3e4-4dc3-aa6c-744b31944901

import Mathlib

lemma randcode_avg {n ℓ : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, φ (Fin.rev i) = - φ i) :
    ∑ u : Fin ℓ → Fin n, ∑ v : Fin ℓ → Fin n, ∑ s, (1 - φ (u s) * φ (v s)) / 2 =
      ((n : ℝ) ^ ℓ) ^ 2 * ((ℓ : ℝ) / 2) := by
  have hzero : ∀ s : Fin ℓ, ∑ u : Fin ℓ → Fin n, φ (u s) = 0 := by
    intro s
    let e : (Fin ℓ → Fin n) ≃ (Fin ℓ → Fin n) := Equiv.piCongrRight fun _ => Fin.revPerm
    have h : ∑ u : Fin ℓ → Fin n, φ (Fin.rev (u s)) = ∑ u : Fin ℓ → Fin n, φ (u s) :=
      Equiv.sum_comp e (fun u => φ (u s))
    simp only [hφ, Finset.sum_neg_distrib] at h
    linarith
  have hcard : (Fintype.card (Fin ℓ → Fin n) : ℝ) = (n : ℝ) ^ ℓ := by
    simp
  calc ∑ u : Fin ℓ → Fin n, ∑ v : Fin ℓ → Fin n, ∑ s, (1 - φ (u s) * φ (v s)) / 2
      = ∑ s, ∑ u : Fin ℓ → Fin n, ∑ v : Fin ℓ → Fin n, (1 - φ (u s) * φ (v s)) / 2 := by
        calc _ = ∑ u : Fin ℓ → Fin n, ∑ s, ∑ v : Fin ℓ → Fin n,
              (1 - φ (u s) * φ (v s)) / 2 :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ s : Fin ℓ, (((n : ℝ) ^ ℓ) ^ 2 / 2) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have : ∀ u : Fin ℓ → Fin n, ∑ v : Fin ℓ → Fin n, (1 - φ (u s) * φ (v s)) / 2 =
            (Fintype.card (Fin ℓ → Fin n) : ℝ) / 2 - φ (u s) * (∑ v : Fin ℓ → Fin n, φ (v s)) / 2 := by
          intro u
          simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, Finset.mul_sum, Finset.sum_div]
          ring
        simp only [this, hzero, mul_zero, zero_div, sub_zero, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcard]
        ring
    _ = ((n : ℝ) ^ ℓ) ^ 2 * ((ℓ : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem solution (ℓ : ℕ) :
    (1 / ((2 : ℝ) ^ ℓ) ^ 2) * ∑ u : Fin ℓ → Fin 2, ∑ v : Fin ℓ → Fin 2,
        ∑ s, (1 - (2 * ((u s : ℕ) : ℝ) - 1) * (2 * ((v s : ℕ) : ℝ) - 1)) / 2 = (ℓ : ℝ) / 2 ∧
    (1 / ((3 : ℝ) ^ ℓ) ^ 2) * ∑ u : Fin ℓ → Fin 3, ∑ v : Fin ℓ → Fin 3,
        ∑ s, (1 - (((u s : ℕ) : ℝ) - 1) * (((v s : ℕ) : ℝ) - 1)) / 2 = (ℓ : ℝ) / 2 := by
  constructor
  · have h := randcode_avg (n := 2) (ℓ := ℓ) (fun i => 2 * ((i : ℕ) : ℝ) - 1) (by
      intro i; fin_cases i <;> simp [Fin.rev] <;> norm_num)
    rw [h]; push_cast; field_simp
  · have h := randcode_avg (n := 3) (ℓ := ℓ) (fun i => ((i : ℕ) : ℝ) - 1) (by
      intro i; fin_cases i <;> simp [Fin.rev] <;> norm_num)
    rw [h]; push_cast; field_simp
