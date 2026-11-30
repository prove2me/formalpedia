-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_hamming_decoding_training_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:40:59.456394+00:00
-- url     : https://prove2.me/submissions/2e7098cf-d108-4e84-9a53-f12d7e3c8fe9

import Theorems.hex_dd.hex_e9.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_training_error_bound

open FoundationsML.MultiClass

theorem solution {X Y : Type*} [DecidableEq Y] {m c : ℕ} (hm : 0 < m)
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, (1 - Real.sign (M (h x) s * f s x)) / 2 ≤
      ∑ s, (1 - Real.sign (M l s * f s x)) / 2)
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      1 / ((m : ℝ) * ρ) * ∑ i, ∑ s, (1 - Real.sign (M (y i) s * f s (x i))) ∧
    (∀ L : ℝ → ℝ, (∀ z, 0 ≤ L z) → 0 < L 0 → (∀ z, z < 0 → L 0 ≤ L z) → 0 < c →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        2 * (c : ℝ) * ((1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i))) /
          (ρ * L 0)) := by
  set H : ℝ → ℝ := fun z => (1 - Real.sign z) / 2 with hH
  have hsign_le : ∀ z : ℝ, Real.sign z ≤ 1 := fun z => by
    rcases Real.sign_apply_eq z with h | h | h <;> rw [h] <;> norm_num
  have hH0 : ∀ z, 0 ≤ H z := fun z => by simp only [hH]; linarith [hsign_le z]
  have hHsym : ∀ z, 2 * H 0 ≤ H z + H (-z) := fun z => by
    simp only [hH, Real.sign_neg, Real.sign_zero]; linarith
  obtain ⟨h1, -⟩ := ecoc_loss_decoding_training_error_bound M hM H hH0 hHsym ρ hρ f h hdec x y
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hHsum : ∑ i, ∑ s, H (M (y i) s * f s (x i)) =
      (1 / 2) * ∑ i, ∑ s, (1 - Real.sign (M (y i) s * f s (x i))) := by
    simp only [hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hHsum] at h1
  simp only [hH, Real.sign_zero] at h1
  have part1 : ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      1 / ((m : ℝ) * ρ) * ∑ i, ∑ s, (1 - Real.sign (M (y i) s * f s (x i))) := by
    rw [div_le_iff₀ hmR]
    have : (1 / ((m : ℝ) * ρ) * ∑ i, ∑ s, (1 - Real.sign (M (y i) s * f s (x i)))) * m =
        (∑ i, ∑ s, (1 - Real.sign (M (y i) s * f s (x i)))) / ρ := by
      field_simp
    rw [this, le_div_iff₀ hρpos]
    linarith
  refine ⟨part1, fun L hL0 hLpos hLneg hc => le_trans part1 ?_⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hpt : ∀ z, 1 - Real.sign z ≤ 2 * L z / L 0 := by
    intro z
    rw [le_div_iff₀ hLpos]
    rcases lt_trichotomy z 0 with hz | hz | hz
    · rw [Real.sign_of_neg hz]; have := hLneg z hz; linarith
    · subst hz; rw [Real.sign_zero]; linarith
    · rw [Real.sign_of_pos hz]; have := hL0 z; linarith
  have hsum : ∑ i, ∑ s, (1 - Real.sign (M (y i) s * f s (x i))) ≤
      ∑ i, ∑ s, 2 * L (M (y i) s * f s (x i)) / L 0 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => hpt _
  have hR : ∑ i, ∑ s, 2 * L (M (y i) s * f s (x i)) / L 0 =
      2 * (∑ i, ∑ s, L (M (y i) s * f s (x i))) / L 0 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hR] at hsum
  have hfac : 2 * (c : ℝ) * ((1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i))) /
      (ρ * L 0) = 1 / ((m : ℝ) * ρ) * (2 * (∑ i, ∑ s, L (M (y i) s * f s (x i))) / L 0) := by
    field_simp
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)
