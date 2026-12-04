-- Prove2me | solution 1 for DelayedGamesMAO.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:50:30.75889+00:00
-- url     : https://prove2.me/submissions/00b49953-ed06-4c92-8e18-ddbb3692a9fd

import Mathlib
import Definitions.hex_46.hex_fd.Def_DelayedGamesMAO_IsAllocationSchedule
import Definitions.hex_c7.hex_23.Def_DelayedGamesMAO_coef
import Definitions.hex_45.hex_f5.Def_DelayedGamesMAO_Ain
import Definitions.hex_5f.hex_c0.Def_DelayedGamesMAO_Aout

open DelayedGamesMAO

lemma l5_not_mem_pending (d : ℕ → ℕ) (t : ℕ) : t ∉ pending d t := by
  simp only [pending, Finset.mem_filter, Finset.mem_Icc]; omega

lemma l5_sum_Icc_eq_pending (d : ℕ → ℕ) (γ : ℝ) (η : ℕ → ℝ) (α : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 (t - 1), remWeight d γ η α t k =
      ∑ k ∈ pending d t, remWeight d γ η α t k := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hkp
  have hk' : k ∉ active d t := by
    simp only [active, Finset.mem_insert, not_or]
    refine ⟨?_, hkp⟩
    simp only [Finset.mem_Icc] at hk; omega
  simp [remWeight, hk']

lemma l5_sum_active (d : ℕ → ℕ) (γ : ℝ) (η : ℕ → ℝ) (α : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ active d t, remWeight d γ η α t k =
      remWeight d γ η α t t + ∑ k ∈ pending d t, remWeight d γ η α t k :=
  Finset.sum_insert (l5_not_mem_pending d t)

lemma l5_sum_range_succ_eq_Icc (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ k ∈ Finset.Icc 1 m, f k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma l5_telescope (f : ℕ → ℝ) (t T : ℕ) (h : t ≤ T) :
    ∑ k ∈ Finset.Icc t T, (f k - f (k + 1)) = f t - f (T + 1) := by
  induction T, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

lemma l5_mem_active (d : ℕ → ℕ) (t k : ℕ) (hk : k ∈ active d t) : k ≤ t ∧ (1 ≤ t → 1 ≤ k) := by
  simp only [active, pending, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hk
  omega

lemma l5_eta_mono (T : ℕ) (η : ℕ → ℝ) (hηmono : ∀ t ∈ Finset.Icc 1 T, η t ≤ η (t + 1))
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ T + 1) : η i ≤ η j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hin ih =>
    exact (ih (by omega)).trans (hηmono n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

theorem solution (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T)
    (γ : ℝ) (hγ : 0 < γ) (η : ℕ → ℝ) (hη1 : η 1 = 0)
    (hηmono : ∀ t ∈ Finset.Icc 1 T, η t ≤ η (t + 1))
    (α : ℕ → ℕ → ℝ) (hα : DelayedGamesMAO.IsAllocationSchedule d T α) :
    (∀ t ∈ Finset.range (T + 1), ∀ s ∈ Finset.range (t + 1),
        0 ≤ DelayedGamesMAO.coef d γ η α (t + 1) s) ∧
      ∀ t ∈ Finset.Icc 1 T, DelayedGamesMAO.Ain (DelayedGamesMAO.coef d γ η α) t =
        DelayedGamesMAO.Aout (DelayedGamesMAO.coef d γ η α) T t := by
  obtain ⟨hα0, hαS⟩ := hα
  have hηnn : ∀ s, 1 ≤ s → s ≤ T + 1 → 0 ≤ η s := fun s h1 h2 =>
    hη1 ▸ l5_eta_mono T η hηmono 1 s le_rfl h1 h2
  -- the sum over the earlier active rounds is the same on both sides
  have key : ∀ t ∈ Finset.Icc 1 T, Ain (coef d γ η α) t =
      beta d γ η t - ∑ k ∈ pending d t, remWeight d γ η α t k := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by simp at ht; omega⟩
    unfold Ain
    rw [Finset.sum_range_succ']
    simp only [coef, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, if_true,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [l5_sum_range_succ_eq_Icc (fun k => remWeight d γ η α m k), l5_sum_range_succ_eq_Icc (fun k => remWeight d γ η α (m + 1) k)]
    have h1 := l5_sum_Icc_eq_pending d γ η α (m + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [beta]; ring
    · have h2 := l5_sum_Icc_eq_pending d γ η α m
      have h3 : ∑ k ∈ Finset.range m, (if k + 1 = m then remainder d γ η α m else 0) =
          remainder d γ η α m := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [Finset.sum_range_succ, if_pos rfl, Finset.sum_eq_zero, zero_add]
        intro k hk
        simp only [Finset.mem_range] at hk
        rw [if_neg (by omega)]
      have h4 := l5_sum_active d γ η α m
      have h5 : ∑ k ∈ Finset.Icc 1 m, remWeight d γ η α m k =
          ∑ k ∈ active d m, remWeight d γ η α m k := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [h4, ← h2, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, add_comm]
      rw [h3, h5]
      simp only [remainder, beta, if_neg (show m ≠ 0 by omega), if_neg (show m + 1 ≠ 0 by omega)]
      ring
  have keyout : ∀ t ∈ Finset.Icc 1 T, Aout (coef d γ η α) T t =
      beta d γ η t - ∑ k ∈ pending d t, remWeight d γ η α t k := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    unfold Aout
    have hc : ∀ k ∈ Finset.Icc t T, coef d γ η α (k + 1) t =
        (if t = k then remainder d γ η α k else 0) +
          (remWeight d γ η α k t - remWeight d γ η α (k + 1) t) := by
      intro k _
      rw [coef, if_neg (show t ≠ 0 by omega), Nat.add_sub_cancel]
      ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_Icc.mpr ⟨le_rfl, ht.2⟩),
      l5_telescope (fun k => remWeight d γ η α k t) t T ht.2]
    have h0 : remWeight d γ η α (T + 1) t = 0 := by
      have : t ∉ active d (T + 1) := by
        have := hd t (Finset.mem_Icc.mpr ht)
        simp only [active, pending, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        omega
      simp [remWeight, this]
    rw [h0, remainder, l5_sum_active]
    ring
  refine ⟨?_, fun t ht => (key t ht).trans (keyout t ht).symm⟩
  intro t ht s hs
  simp only [Finset.mem_range] at ht hs
  have hQ : ∀ m, 0 ≤ (Qrun d m : ℝ) := fun m => Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [coef, if_pos rfl, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · simp only [beta]
      norm_num [hη1]
      exact mul_nonneg hγ.le (hQ 1)
    · simp only [beta, if_neg (show t ≠ 0 by omega), if_neg (show t + 1 ≠ 0 by omega)]
      have h1 := hηmono t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
      have h2 : (Qrun d t : ℝ) ≤ Qrun d (t + 1) := by
        exact_mod_cast Finset.sup_mono (Finset.Icc_subset_Icc_right (by omega))
      nlinarith
  · rw [coef, if_neg (show s ≠ 0 by omega), Nat.add_sub_cancel]
    -- the remaining weight of round `s` does not increase from `t` to `t + 1`
    have hdec : 0 ≤ remWeight d γ η α t s - remWeight d γ η α (t + 1) s := by
      have hαts : 0 ≤ α t s :=
        hα0 t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
      by_cases hA : s ∈ active d (t + 1)
      · have hA' : s ∈ active d t := by
          simp only [active, pending, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hA ⊢
          omega
        have hmono := (hαS s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)).1 t
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simp only [remWeight, if_pos hA, if_pos hA']
        nlinarith [hηnn s hs1 (by omega)]
      · simp only [remWeight, if_neg hA]
        split_ifs
        · nlinarith [hηnn s hs1 (by omega)]
        · simp
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl]
      have hb : 0 ≤ remainder d γ η α s := by
        have hS := (hαS s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)).2.2.2
        have hsum : ∑ k ∈ active d s, remWeight d γ η α s k =
            γ * (q d s : ℝ) + ∑ k ∈ active d s, η k * α s k := by
          rw [q, Finset.sum_congr rfl (fun k hk => by rw [remWeight, if_pos hk]),
            Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hle : ∑ k ∈ active d s, η k * α s k ≤ ∑ k ∈ active d s, η s * α s k := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hk1, hk2⟩ := l5_mem_active d s k hk
          exact mul_le_mul_of_nonneg_right
            (l5_eta_mono T η hηmono k s (hk2 hs1) hk1 (by omega))
            (hα0 s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩) k
              (Finset.mem_Icc.mpr ⟨hk2 hs1, hk1⟩))
        rw [← Finset.mul_sum] at hle
        have hqQ : (q d s : ℝ) ≤ Qrun d s := by
          exact_mod_cast Finset.le_sup (f := q d) (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩)
        have hηs := hηnn s hs1 (by omega)
        rw [remainder, hsum, beta, if_neg (show s ≠ 0 by omega)]
        nlinarith
      linarith
    · rw [if_neg hst]
      linarith
