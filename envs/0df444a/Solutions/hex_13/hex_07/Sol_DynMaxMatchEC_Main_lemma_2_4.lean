-- Prove2me | solution 1 for DynMaxMatchEC.Main.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:03:52.737558+00:00
-- url     : https://prove2.me/submissions/42e97368-6fac-4866-b400-97a20c35101c

import Mathlib
import Definitions.hex_e5.hex_29.Def_DynMaxMatchEC_Main_HittingGame

open DynMaxMatchEC.Main Finset

namespace DMMLemma24

noncomputable def H (k : ℕ) : ℝ := ((harmonic k : ℚ) : ℝ)

lemma H_succ (k : ℕ) : H (k + 1) = H k + 1 / ((k : ℝ) + 1) := by
  simp [H, harmonic_succ]

lemma H_zero : H 0 = 0 := by simp [H]

lemma H_mono : Monotone H := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [H_succ]
  have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  linarith

lemma H_gap (k r : ℕ) : (r : ℝ) ≤ ((k : ℝ) + r) * (H (k + r) - H k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, H_succ]
    push_cast
    have hk : (0 : ℝ) ≤ k := by positivity
    have h1 : (0 : ℝ) ≤ H (k + r) - H k := by
      have := H_mono (Nat.le_add_right k r); linarith
    have e : ((k : ℝ) + (r + 1)) * (H (k + r) + 1 / ((k : ℝ) + r + 1) - H k)
        = ((k : ℝ) + r) * (H (k + r) - H k) + (H (k + r) - H k) + 1 := by
      field_simp
      ring
    rw [e]
    linarith

/-- The bound on the sum of any `k` counters. -/
noncomputable def G (n h r k : ℕ) : ℝ := (h : ℝ) * k / r * (1 + H n - H k)

lemma G_nonneg (n h r k : ℕ) (hk : k ≤ n) : 0 ≤ G n h r k := by
  unfold G
  have := H_mono hk
  have : (0 : ℝ) ≤ (h : ℝ) * k / r := by positivity
  nlinarith

lemma G_mono_succ (n h r k : ℕ) (hk : k + 1 ≤ n) : G n h r k ≤ G n h r (k + 1) := by
  unfold G
  rw [H_succ]
  have hm := H_mono hk
  rw [H_succ] at hm
  have hc : (0 : ℝ) ≤ (h : ℝ) / r := by positivity
  have e : (h : ℝ) * ((k + 1 : ℕ) : ℝ) / r * (1 + H n - (H k + 1 / ((k : ℝ) + 1)))
      - (h : ℝ) * k / r * (1 + H n - H k)
      = (h : ℝ) / r * (H n - (H k + 1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1)) := by
    push_cast
    field_simp
    ring
  have : 0 ≤ (h : ℝ) / r * (H n - (H k + 1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1)) := by
    apply mul_nonneg hc
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  linarith

lemma G_mono (n h r a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : G n h r a ≤ G n h r b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (G_mono_succ n h r b hb)

lemma G_recur (n h r k : ℕ) (hr : 1 ≤ r) (_hkr : k + r ≤ n) :
    (k : ℝ) * (G n h r (k + r) + h) ≤ ((k : ℝ) + r) * G n h r k := by
  unfold G
  have hg := H_gap k r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hk : (0 : ℝ) ≤ k := by positivity
  have hh : (0 : ℝ) ≤ h := by positivity
  have e : ((k : ℝ) + r) * ((h : ℝ) * k / r * (1 + H n - H k))
      - (k : ℝ) * ((h : ℝ) * ((k + r : ℕ) : ℝ) / r * (1 + H n - H (k + r)) + h)
      = (h : ℝ) * k / r * (((k : ℝ) + r) * (H (k + r) - H k) - r) := by
    push_cast
    field_simp
    ring
  have : 0 ≤ (h : ℝ) * k / r * (((k : ℝ) + r) * (H (k + r) - H k) - r) := by
    apply mul_nonneg (by positivity); linarith
  linarith

lemma load_sum {n : ℕ} (h : ℕ) (N : Fin n → ℕ) (m : LoadMove n) (hm : m.IsValid h)
    (T : Finset (Fin n)) : ∑ j ∈ T, afterLoad N m j ≤ ∑ j ∈ T, N j + h := by
  have h1 : ∑ j ∈ T, afterLoad N m j ≤ ∑ j ∈ T, (N j + m.hit j) := by
    apply Finset.sum_le_sum; intro j _
    unfold afterLoad; split_ifs <;> omega
  have h2 : ∑ j ∈ T, m.hit j ≤ ∑ j, m.hit j := Finset.sum_le_sum_of_subset (subset_univ T)
  rw [Finset.sum_add_distrib] at h1
  have := hm.1
  omega

theorem invariant {n h r : ℕ} (hr : 1 ≤ r) {N : Fin n → ℕ} (hN : Reachable h r N) :
    ∀ T : Finset (Fin n), (∑ j ∈ T, (N j : ℝ)) ≤ G n h r (min T.card (n - r)) := by
  induction hN with
  | init =>
    intro T
    simp only [Nat.cast_zero, Finset.sum_const_zero]
    exact G_nonneg _ _ _ _ (by omega)
  | step N m R _ hm hR ih =>
    intro T
    set M := afterLoad N m with hMdef
    obtain ⟨hRP, hRc, hRg⟩ := hR
    generalize hP : Finset.univ.filter (fun j => 0 < M j) = P at hRP hRc
    by_cases hcase : P.card ≤ r
    · have hRc' : R.card = P.card := by rw [hRc]; omega
      have hReq : R = P := Finset.eq_of_subset_of_card_le hRP (by omega)
      have hz : ∀ j, afterReset M R j = 0 := by
        intro j
        unfold afterReset
        split_ifs with hj
        · rfl
        · rw [hReq, ← hP] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          omega
      simp only [hz, Nat.cast_zero, Finset.sum_const_zero]
      exact G_nonneg _ _ _ _ (by omega)
    · have hRr : R.card = r := by rw [hRc]; omega
      set T' := T \ R with hT'
      have hdisj : Disjoint T' R := Finset.sdiff_disjoint
      have hsumT : ∑ j ∈ T, (afterReset M R j : ℝ) = ∑ j ∈ T', (M j : ℝ) := by
        rw [hT', ← Finset.sum_sdiff (Finset.inter_subset_left : T ∩ R ⊆ T)]
        have : ∑ j ∈ T ∩ R, (afterReset M R j : ℝ) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have : j ∈ R := (Finset.mem_inter.1 hj).2
          simp [afterReset, this]
        rw [this, add_zero, Finset.sdiff_inter_self_left]
        apply Finset.sum_congr rfl; intro j hj
        have : j ∉ R := (Finset.mem_sdiff.1 hj).2
        simp [afterReset, this]
      rw [hsumT]
      have hcardU : (T' ∪ R).card = T'.card + r := by
        rw [Finset.card_union_of_disjoint hdisj, hRr]
      have hkn : T'.card + r ≤ n := by
        have := Finset.card_le_univ (T' ∪ R); simp only [Fintype.card_fin] at this; omega
      have hkT : T'.card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
      have havg : (r : ℝ) * (∑ j ∈ T', (M j : ℝ)) ≤ (T'.card : ℝ) * ∑ j ∈ R, (M j : ℝ) := by
        have e1 : (r : ℝ) * (∑ j ∈ T', (M j : ℝ)) = ∑ i ∈ R, ∑ j ∈ T', (M j : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hRr]
        have e2 : (T'.card : ℝ) * ∑ j ∈ R, (M j : ℝ) = ∑ i ∈ R, ∑ j ∈ T', (M i : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]
        rw [e1, e2]
        apply Finset.sum_le_sum; intro i hi
        apply Finset.sum_le_sum; intro j hj
        exact_mod_cast hRg i hi j (Finset.disjoint_left.1 hdisj hj)
      have hst : (∑ j ∈ T', (M j : ℝ)) + ∑ j ∈ R, (M j : ℝ)
          ≤ ∑ j ∈ T' ∪ R, (N j : ℝ) + h := by
        rw [← Finset.sum_union hdisj]
        have := load_sum h N m hm (T' ∪ R)
        rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at this
        exact this
      have hihU := ih (T' ∪ R)
      rw [hcardU] at hihU
      have hGm : G n h r (min (T'.card + r) (n - r)) ≤ G n h r (T'.card + r) :=
        G_mono _ _ _ _ _ (min_le_left _ _) hkn
      have hrec := G_recur n h r T'.card hr hkn
      have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
      have hk0 : (0 : ℝ) ≤ T'.card := Nat.cast_nonneg _
      have hpos : (0 : ℝ) < T'.card + r := by linarith
      have key : ((T'.card : ℝ) + r) * (∑ j ∈ T', (M j : ℝ))
          ≤ ((T'.card : ℝ) + r) * G n h r T'.card := by
        nlinarith
      have hsG := le_of_mul_le_mul_left key hpos
      have hGk : G n h r T'.card ≤ G n h r (min T.card (n - r)) :=
        G_mono _ _ _ _ _ (le_min hkT (by omega)) (by omega)
      exact hsG.trans hGk

end DMMLemma24

open DMMLemma24 in
theorem solution (n h r : ℕ) (hn : 1 ≤ n) (hh : 1 ≤ h) (hr : 1 ≤ r) (N : Fin n → ℕ)
    (hN : DynMaxMatchEC.Main.Reachable h r N) (j : Fin n) :
    (N j : ℝ) ≤ 3 * h * Real.logb 2 n / r := by
  have hinv := invariant hr hN {j}
  simp only [Finset.sum_singleton, Finset.card_singleton] at hinv
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  by_cases hnr : n ≤ r
  · have : min 1 (n - r) = 0 := by omega
    rw [this] at hinv
    simp only [G, Nat.cast_zero, mul_zero, zero_div, zero_mul] at hinv
    have : (0 : ℝ) ≤ 3 * h * Real.logb 2 n / r := by positivity
    linarith
  · have : min 1 (n - r) = 1 := by omega
    rw [this] at hinv
    have hG1 : G n h r 1 = (h : ℝ) / r * H n := by
      unfold G
      have : H 1 = 1 := by rw [show (1 : ℕ) = 0 + 1 from rfl, H_succ, H_zero]; norm_num
      rw [this]; push_cast; ring
    rw [hG1] at hinv
    have hH : H n ≤ 1 + Real.log n := harmonic_le_one_add_log n
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hl2b : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hl2c : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hb : 1 + Real.log n ≤ 3 * Real.logb 2 n := by
      rw [Real.logb, mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    have hhr : (0 : ℝ) ≤ (h : ℝ) / r := by positivity
    calc (N j : ℝ) ≤ (h : ℝ) / r * H n := hinv
      _ ≤ (h : ℝ) / r * (3 * Real.logb 2 n) := by
          apply mul_le_mul_of_nonneg_left (hH.trans hb) hhr
      _ = 3 * h * Real.logb 2 n / r := by ring
