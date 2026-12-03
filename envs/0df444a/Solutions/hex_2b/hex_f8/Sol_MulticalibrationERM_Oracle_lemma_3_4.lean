-- Prove2me | solution 1 for MulticalibrationERM.Oracle.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:16:20.971814+00:00
-- url     : https://prove2.me/submissions/e983f434-0115-4a4f-8e55-d9cfd9ad1b83

import Mathlib
import Definitions.hex_47.hex_df.Def_MulticalibrationERM_Oracle_Setting
import Definitions.hex_4c.hex_71.Def_MulticalibrationERM_Oracle_Forecast

open MulticalibrationERM.Oracle

namespace MulticalERMSol34

lemma sum_ite_mul {K : ℕ} (i : ℕ) (hi : i < K + 1) (x : ℝ) (g : Fin (K + 1) → ℝ) :
    ∑ j : Fin (K + 1), (if (j : ℕ) = i then x else 0) * g j = x * g ⟨i, hi⟩ := by
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma coef_eq {K : ℕ} (a : Fin (K + 1) → ℝ) (i : ℕ) (h : i < K + 1) :
    coef a i = a ⟨i, h⟩ := by
  simp [coef, h]

lemma findIdx_range (n : ℕ) (p : ℕ → Bool) (h : ∃ j < n, p j = true) :
    (List.range n).findIdx p < n ∧ p ((List.range n).findIdx p) = true := by
  obtain ⟨j, hj, hp⟩ := h
  have hlt : (List.range n).findIdx p < (List.range n).length :=
    List.findIdx_lt_length_of_exists ⟨j, List.mem_range.2 hj, hp⟩
  refine ⟨by simpa using hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  simpa using this

lemma cross_spec (K lo hi : ℕ) (a : Fin (K + 1) → ℝ) (h0 : coef a lo < 0)
    (h1 : 0 < coef a hi) (hlh : lo ≤ hi) :
    crossOffset K lo hi a < hi - lo ∧ coef a (lo + crossOffset K lo hi a) ≤ 0 ∧
      0 < coef a (lo + crossOffset K lo hi a + 1) := by
  classical
  have hlt : lo < hi := by
    rcases Nat.eq_or_lt_of_le hlh with h | h
    · subst h; linarith
    · exact h
  have hex : ∃ j, 0 < coef a (lo + j + 1) := by
    refine ⟨hi - lo - 1, ?_⟩
    have : lo + (hi - lo - 1) + 1 = hi := by omega
    rw [this]; exact h1
  have hjle : Nat.find hex ≤ hi - lo - 1 := by
    apply Nat.find_min'
    have : lo + (hi - lo - 1) + 1 = hi := by omega
    rw [this]; exact h1
  have hq : coef a (lo + Nat.find hex) ≤ 0 := by
    rcases hk : Nat.find hex with _ | k
    · simpa using h0.le
    · have := Nat.find_min hex (show k < Nat.find hex by omega)
      push Not at this
      simpa [Nat.add_assoc] using this
  have hp := Nat.find_spec hex
  unfold crossOffset
  obtain ⟨h2, h3⟩ := findIdx_range (hi - lo)
    (fun j => decide (coef a (lo + j) ≤ 0 ∧ 0 < coef a (lo + j + 1)))
    ⟨Nat.find hex, by omega, by simp [hq, hp]⟩
  simp only [decide_eq_true_eq] at h3
  exact ⟨h2, h3.1, h3.2⟩

theorem main (K : ℕ) (hK : 1 ≤ K) (lo hi : ℕ) (hlh : lo ≤ hi) (hhK : hi ≤ K)
    (a : Fin (K + 1) → ℝ) :
    IsDist (minimax K lo hi a) ∧
      (∀ v : Fin (K + 1), minimax K lo hi a v ≠ 0 → lo ≤ (v : ℕ) ∧ (v : ℕ) ≤ hi) ∧
      AdjSupport (minimax K lo hi a) ∧
      (minimaxOps K lo hi a : ℝ) ≤ 7 * (K + 1) ∧
      ∀ y ∈ Set.Icc ((lo : ℝ) / K) ((hi : ℝ) / K),
        (gridMean (minimax K lo hi a) - y) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (K + 1) => lo ≤ (v : ℕ) ∧ (v : ℕ) ≤ hi),
            minimax K lo hi a v * a v ≤ 0 := by
  have hops : (minimaxOps K lo hi a : ℝ) ≤ 7 * (K + 1) := by
    have : minimaxOps K lo hi a ≤ 7 * (K + 1) := by
      unfold minimaxOps
      split_ifs <;> omega
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hlo : lo < K + 1 := by omega
  have hhi : hi < K + 1 := by omega
  by_cases hA : 0 ≤ coef a lo
  · have hP : minimax K lo hi a = fun j : Fin (K + 1) => if (j : ℕ) = lo then (1 : ℝ) else 0 := by
      funext j; simp [minimax, hA]
    rw [hP]
    have hsupp : ∀ v : Fin (K + 1), (if (v : ℕ) = lo then (1 : ℝ) else 0) ≠ 0 →
        lo ≤ (v : ℕ) ∧ (v : ℕ) ≤ hi := by
      intro v hv
      by_cases h : (v : ℕ) = lo
      · omega
      · simp [h] at hv
    refine ⟨⟨fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩, hsupp, ⟨lo, fun j hj => ?_⟩, hops, ?_⟩
    · have := sum_ite_mul lo hlo 1 (fun _ => 1); simpa using this
    · left; by_contra h; simp [h] at hj
    · intro y hy
      rw [Finset.sum_filter_of_ne (fun v _ hv => hsupp v (left_ne_zero_of_mul hv)),
        sum_ite_mul lo hlo 1 a]
      have hm : gridMean (fun j : Fin (K + 1) => if (j : ℕ) = lo then (1 : ℝ) else 0) =
          (lo : ℝ) / K := by
        unfold gridMean; rw [sum_ite_mul lo hlo 1 (gv K)]; simp [gv]
      rw [hm, ← coef_eq a lo hlo]
      have : (lo : ℝ) / K - y ≤ 0 := by linarith [hy.1]
      nlinarith
  by_cases hB : coef a hi ≤ 0
  · have hP : minimax K lo hi a = fun j : Fin (K + 1) => if (j : ℕ) = hi then (1 : ℝ) else 0 := by
      funext j; simp [minimax, hA, hB]
    rw [hP]
    have hsupp : ∀ v : Fin (K + 1), (if (v : ℕ) = hi then (1 : ℝ) else 0) ≠ 0 →
        lo ≤ (v : ℕ) ∧ (v : ℕ) ≤ hi := by
      intro v hv
      by_cases h : (v : ℕ) = hi
      · omega
      · simp [h] at hv
    refine ⟨⟨fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩, hsupp, ⟨hi, fun j hj => ?_⟩, hops, ?_⟩
    · have := sum_ite_mul hi hhi 1 (fun _ => 1); simpa using this
    · left; by_contra h; simp [h] at hj
    · intro y hy
      rw [Finset.sum_filter_of_ne (fun v _ hv => hsupp v (left_ne_zero_of_mul hv)),
        sum_ite_mul hi hhi 1 a]
      have hm : gridMean (fun j : Fin (K + 1) => if (j : ℕ) = hi then (1 : ℝ) else 0) =
          (hi : ℝ) / K := by
        unfold gridMean; rw [sum_ite_mul hi hhi 1 (gv K)]; simp [gv]
      rw [hm, ← coef_eq a hi hhi]
      have : 0 ≤ (hi : ℝ) / K - y := by linarith [hy.2]
      nlinarith
  push Not at hA hB
  obtain ⟨hoff, hc0, hc1⟩ := cross_spec K lo hi a hA hB hlh
  set c := lo + crossOffset K lo hi a with hc
  set lam := coef a (c + 1) / (coef a (c + 1) - coef a c) with hlam
  have hc1K : c + 1 < K + 1 := by omega
  have hcK : c < K + 1 := by omega
  have hden : 0 < coef a (c + 1) - coef a c := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hc1.le hden.le
  have hlam1 : 0 ≤ 1 - lam := by
    rw [hlam, sub_nonneg, div_le_one hden]; linarith
  have hzero : lam * coef a c + (1 - lam) * coef a (c + 1) = 0 := by
    rw [hlam]; field_simp; ring
  have hP : minimax K lo hi a =
      fun j : Fin (K + 1) => if (j : ℕ) = c then lam else if (j : ℕ) = c + 1 then 1 - lam else 0 := by
    funext j; simp only [minimax, not_le.2 hA, not_le.2 hB, if_false]; rfl
  rw [hP]
  have hsplit : ∀ g : Fin (K + 1) → ℝ,
      ∑ j : Fin (K + 1),
          (if (j : ℕ) = c then lam else if (j : ℕ) = c + 1 then 1 - lam else 0) * g j =
        lam * g ⟨c, hcK⟩ + (1 - lam) * g ⟨c + 1, hc1K⟩ := by
    intro g
    rw [← sum_ite_mul c hcK lam g, ← sum_ite_mul (c + 1) hc1K (1 - lam) g,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : (j : ℕ) = c
    · simp [h1]
    · by_cases h2 : (j : ℕ) = c + 1 <;> simp [h1, h2]
  have hsupp : ∀ v : Fin (K + 1),
      (if (v : ℕ) = c then lam else if (v : ℕ) = c + 1 then 1 - lam else 0) ≠ 0 →
        lo ≤ (v : ℕ) ∧ (v : ℕ) ≤ hi := by
    intro v hv
    by_cases h1 : (v : ℕ) = c
    · omega
    · by_cases h2 : (v : ℕ) = c + 1
      · omega
      · simp [h1, h2] at hv
  refine ⟨⟨fun j => by dsimp only; split_ifs <;> first | assumption | exact le_refl _, ?_⟩, hsupp,
    ⟨c, fun j hj => ?_⟩, hops, ?_⟩
  · have := hsplit (fun _ => 1); simp only [mul_one] at this; rw [this]; ring
  · by_contra h; push Not at h; simp [h.1, h.2] at hj
  · intro y _
    rw [Finset.sum_filter_of_ne (fun v _ hv => hsupp v (left_ne_zero_of_mul hv)), hsplit a,
      ← coef_eq a c hcK, ← coef_eq a (c + 1) hc1K, hzero, mul_zero]

end MulticalERMSol34

theorem solution :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : ℕ), 1 ≤ K → ∀ a : Fin (K + 1) → ℝ, (∀ v, a v ∈ Set.Icc (-1 : ℝ) 1) →
      IsDist (minimax K 0 K a) ∧ AdjSupport (minimax K 0 K a) ∧
      (minimaxOps K 0 K a : ℝ) ≤ C * (K + 1) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        (gridMean (minimax K 0 K a) - y) * ∑ v, minimax K 0 K a v * a v ≤ 0 := by
  refine ⟨7, by norm_num, fun K hK a _ => ?_⟩
  obtain ⟨h1, -, h3, h4, h5⟩ := MulticalERMSol34.main K hK 0 K (Nat.zero_le K) le_rfl a
  refine ⟨h1, h3, h4, fun y hy => ?_⟩
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hy' : y ∈ Set.Icc ((0 : ℕ) / (K : ℝ)) ((K : ℝ) / K) := by
    simpa [div_self hK0] using hy
  have := h5 y hy'
  rwa [Finset.filter_true_of_mem (fun v _ => ⟨Nat.zero_le _, Nat.lt_succ_iff.1 v.2⟩)] at this
