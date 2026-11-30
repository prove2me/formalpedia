-- Prove2me | solution 1 for PrattColoring.Barrier.palette_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:14:28.993786+00:00
-- url     : https://prove2.me/submissions/39651d37-fd99-44e9-b068-67d4fad40813

import Definitions.hex_42.hex_36.Def_PrattColoring_Barrier_Setting

open PrattColoring.Barrier

theorem solution (k : ℕ) (hk : 3 ≤ k) (η : ℝ)
    (hη : η ≤ 1 / (6 * (k - 1 : ℝ)))
    (p u : Fin k → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (D : Finset (Fin k)) (hD : D.Nonempty)
    (hpDpos : 0 < paletteMass p D) (hpDlt : paletteMass p D < 1 / 2 + η)
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1)
    (hu_support : ∀ i, i ∉ D → u i = 0) :
    (∃ i ∈ D, ∃ j ∈ D, 1 / 2 + 1 / (6 * (k : ℝ)) < paletteMass u {i, j}) ∨
      (∃ i ∈ D, paletteMass p (D.erase i) < 1 / 2 - η ∧
        1 / 2 + 1 / (3 * (k : ℝ)) < paletteMass u (D.erase i)) := by
  classical
  unfold paletteMass at *
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  -- u(D) = 1
  have huD : ∑ i ∈ D, u i = 1 := by
    rw [← hu_sum, ← Finset.sum_subset (Finset.subset_univ D)]
    intro x _ hx; exact hu_support x hx
  have hcardD : D.card ≤ k := by simpa using Finset.card_le_univ D
  by_cases hA : ∃ i ∈ D, 1 / 2 - 1 / (3 * (k : ℝ)) ≤ u i
  · left
    obtain ⟨i, hi, hui⟩ := hA
    by_cases hDi : D.erase i = ∅
    · refine ⟨i, hi, i, hi, ?_⟩
      have hDs : D = {i} := by
        ext x; constructor
        · intro hx; by_contra hne
          have : x ∈ D.erase i := Finset.mem_erase.2 ⟨by simpa using hne, hx⟩
          rw [hDi] at this; simp at this
        · intro hx; simp at hx; subst hx; exact hi
      rw [hDs] at huD
      simp only [Finset.sum_singleton] at huD
      simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton, huD]
      have : (0:ℝ) < 6 * k := by positivity
      rw [div_add_div _ _ (by norm_num) this.ne', div_lt_one (by positivity)]
      nlinarith
    · have hne : (D.erase i).Nonempty := Finset.nonempty_iff_ne_empty.2 hDi
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (D.erase i) u hne
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      refine ⟨i, hi, j, (Finset.mem_erase.1 hj).2, ?_⟩
      have hsum_ij : ∑ x ∈ ({i, j} : Finset (Fin k)), u x = u i + u j := by
        rw [Finset.sum_pair (Ne.symm hji)]
      rw [hsum_ij]
      have herase : ∑ x ∈ D.erase i, u x = 1 - u i := by
        rw [← Finset.sum_erase_add D u hi] at huD; linarith
      have hcarde : ((D.erase i).card : ℝ) ≤ k - 1 := by
        rw [Finset.card_erase_of_mem hi]
        have : 1 ≤ D.card := Finset.card_pos.2 hD
        rw [Nat.cast_sub this]; push_cast; linarith [(by exact_mod_cast hcardD : (D.card:ℝ) ≤ k)]
      have hle : ∑ x ∈ D.erase i, u x ≤ (D.erase i).card * u j := by
        have := Finset.sum_le_card_nsmul (D.erase i) u (u j) hjmax
        simpa [nsmul_eq_mul] using this
      have hui1 : u i ≤ 1 := by
        have := Finset.single_le_sum (fun x _ => hu_nonneg x) hi (f := u)
        linarith
      have huj : (1 - u i) ≤ (k - 1) * u j := by
        have hj0 : 0 ≤ u j := hu_nonneg j
        nlinarith
      -- u j ≥ (1-u i)/(k-1)
      have hk1 : (0:ℝ) < k - 1 := by linarith
      have hk0 : (0:ℝ) < k := by linarith
      -- goal: 1/2 + 1/(6k) < u i + u j
      have key : (1/2 + 1/(6*k)) * (k - 1) < (u i + u j) * (k - 1) := by
        have h1 : (u i + u j) * (k - 1) ≥ u i * (k - 1) + (1 - u i) := by nlinarith
        have h2 : u i * (k - 1) + (1 - u i) = u i * (k - 2) + 1 := by ring
        have h3 : u i * (k - 2) ≥ (1/2 - 1/(3*k)) * (k - 2) := by
          apply mul_le_mul_of_nonneg_right hui; linarith
        have h4 : (1/2 - 1/(3*(k:ℝ))) * ((k:ℝ) - 2) + 1 - (1/2 + 1/(6*(k:ℝ))) * ((k:ℝ) - 1) = 5 / (6 * (k:ℝ)) := by
          field_simp; ring
        have h5 : (0:ℝ) < 5 / (6 * k) := by positivity
        linarith
      exact lt_of_mul_lt_mul_right key hk1.le
  · right
    push Not at hA
    have hDne : D ≠ Finset.univ := by
      intro h
      rw [h, hp_sum] at hpDlt
      have : η ≤ 1/12 := by
        calc η ≤ 1 / (6 * (k - 1 : ℝ)) := hη
          _ ≤ 1 / 12 := by
            apply one_div_le_one_div_of_le (by norm_num); linarith
      linarith
    have hcardD' : D.card ≤ k - 1 := by
      have : D.card < k := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hDne)
        simpa using this
      omega
    obtain ⟨i, hi, himax⟩ := Finset.exists_max_image D p hD
    refine ⟨i, hi, ?_, ?_⟩
    · have hle : ∑ x ∈ D, p x ≤ D.card * p i := by
        have := Finset.sum_le_card_nsmul D p (p i) himax
        simpa [nsmul_eq_mul] using this
      have hcR : (D.card : ℝ) ≤ k - 1 := by
        have : 1 ≤ k := by omega
        have h := (by exact_mod_cast hcardD' : (D.card:ℝ) ≤ ((k - 1 : ℕ) : ℝ))
        rw [Nat.cast_sub this] at h; simpa using h
      have hpi0 : 0 ≤ p i := hp_nonneg i
      have hPi : ∑ x ∈ D, p x ≤ (k - 1) * p i := by nlinarith
      have herase : ∑ x ∈ D.erase i, p x = ∑ x ∈ D, p x - p i := by
        rw [← Finset.sum_erase_add D p hi]; ring
      rw [herase]
      set P := ∑ x ∈ D, p x
      have hk1 : (0:ℝ) < k - 1 := by linarith
      -- P - p i ≤ P*(k-2)/(k-1)
      have h1 : (P - p i) * (k - 1) ≤ P * (k - 2) := by nlinarith
      have h2 : P * (k - 2) < (1/2 + η) * (k - 2) := by
        apply mul_lt_mul_of_pos_right hpDlt; linarith
      have h3 : (1/2 + η) * (k - 2) ≤ (1/2 - η) * (k - 1) := by
        have : η * (6 * (k - 1)) ≤ 1 := by
          have h6 : (0:ℝ) < 6 * (k - 1) := by linarith
          have := mul_le_mul_of_nonneg_right hη h6.le
          rwa [one_div_mul_cancel h6.ne'] at this
        nlinarith
      have : (P - p i) * (k - 1) < (1/2 - η) * (k - 1) := by linarith
      exact lt_of_mul_lt_mul_right this hk1.le
    · have herase : ∑ x ∈ D.erase i, u x = 1 - u i := by
        rw [← Finset.sum_erase_add D u hi] at huD; linarith
      rw [herase]
      have := hA i hi
      linarith
