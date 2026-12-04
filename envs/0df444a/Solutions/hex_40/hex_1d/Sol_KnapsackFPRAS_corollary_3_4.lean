-- Prove2me | solution 1 for KnapsackFPRAS.corollary_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:47:37.411086+00:00
-- url     : https://prove2.me/submissions/f7695f55-d1bc-4792-9199-e337486eba52

import Mathlib
import Definitions.hex_8a.hex_4a.Def_KnapsackFPRAS_Tilt
import Definitions.hex_8d.hex_1d.Def_KnapsackFPRAS_Rounding

open KnapsackFPRAS

lemma kf34_Q_nonneg {n : ℕ} (v : Fin n → ℝ) (lam : ℝ) (X : Finset (Fin n)) :
    0 ≤ Tilt.Q v lam X := by
  unfold Tilt.Q Tilt.Z
  exact div_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => by positivity)

lemma kf34_card_le {n : ℕ} (w : Fin n → ℕ) (T : ℕ) (m : ℝ)
    (X : Finset (Fin n)) :
    ((X ∩ Rounding.classIdx T w m).card : ℝ) * ((T : ℝ) / m) ≤ ∑ i ∈ X, (w i : ℝ) := by
  calc ((X ∩ Rounding.classIdx T w m).card : ℝ) * ((T : ℝ) / m)
      = ∑ _i ∈ X ∩ Rounding.classIdx T w m, (T : ℝ) / m := by simp
    _ ≤ ∑ i ∈ X ∩ Rounding.classIdx T w m, (w i : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [Finset.mem_inter, Rounding.classIdx, Finset.mem_filter] at hi
        exact hi.2.2.1.le
    _ ≤ ∑ i ∈ X, (w i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          fun i _ _ => by positivity

theorem solution {n : ℕ} (w : Fin n → ℕ) (T : ℕ)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ T) (hsum : T < ∑ i, w i)
    (lam : ℝ) (hexp : Tilt.expWeight (fun i => (w i : ℝ)) lam ≤ 2 * T)
    (m : ℝ) (hm : 1 ≤ m) :
    ∑ X : Finset (Fin n), Tilt.Q (fun i => (w i : ℝ)) lam X *
      ((X ∩ Rounding.classIdx T w m).card : ℝ) ≤ 2 * m := by
  have hm0 : 0 < m := by linarith
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hsum
    · have := hw ⟨0, hn⟩; omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 0 < (T : ℝ) / m := div_pos hTr hm0
  have key : (∑ X : Finset (Fin n), Tilt.Q (fun i => (w i : ℝ)) lam X *
      ((X ∩ Rounding.classIdx T w m).card : ℝ)) * ((T : ℝ) / m) ≤ 2 * T := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun X _ => ?_) hexp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (kf34_card_le w T m X)
      (kf34_Q_nonneg _ lam X)
  have h2 : 2 * (T : ℝ) = 2 * m * ((T : ℝ) / m) := by field_simp
  rw [h2] at key
  exact le_of_mul_le_mul_right key hc
